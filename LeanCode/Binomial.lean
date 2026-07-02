import Mathlib

/-!
# Binomial Distribution in Lean

This file contains several definitions of the binomial distribution as a probability mass function (PMF), along with key properties and recurrence relations.

## Contents

1. Definitions
    - Recursive definition (`binomRecursive`)
    - Convolution definition (`binomConvolution`)
    - Closed formula (mathlib-style, `binomMathlib`)
2. Helper Lemmas for ENNReal/NNReal/PMF
3. Main Theorems
    - Application lemmas
    - Recurrence relations
    - Equivalence of definitions
4. TODOs and Plan for Completing Proofs
-/

open ENNReal NNReal

/-! ## 1. Definitions -/

section Definitions

/-- Recursive definition of the binomial PMF (Joachim Breitner) -/
noncomputable def binomRecursive (p : ℝ≥0∞) (h : p ≤ 1) : (n : ℕ) → PMF (Fin (n+1))
  | 0 => PMF.pure 0
  | n+1 => do
    let Success ← PMF.bernoulli p h
    let X ← binomRecursive p h n
    if Success then
      return X.succ
    else
      return X.castSucc

/-- Binomial as a convolution (Kyle Miller) -/
noncomputable def binomConvolution (p : ℝ≥0∞) (h : p ≤ 1) (n : ℕ) : PMF ℕ := do
  let results ← sequence <| List.replicate n (PMF.bernoulli p h)
  return results.count true

/-- Mathlib-style closed formula for the binomial PMF -/
def binomMathlib (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) : PMF (Fin (n + 1)) :=
  .ofFintype (fun i =>
      -- Using `toNNReal` here makes this computable
      ↑(p^(i : ℕ) * (1-p)^((Fin.last n - i) : ℕ) * (n.choose i : ℕ))) (by
    dsimp only
    norm_cast
    convert (add_pow p (1-p) n).symm
    · rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      exact dif_pos hi
    · rw [add_tsub_cancel_of_le (mod_cast h), one_pow])

end Definitions

/-! ## 2. Helper Lemmas -/

section HelperLemmas

/-! ### ENNReal Conversion Utilities -/
namespace ENNReal

/-- Helper lemma to show things in NNReal numbers instead -/
theorem toNNReal_eq_coe_iff (x : ℝ≥0∞) (y : ℝ≥0) (hx : x ≠ ∞) :
    x.toNNReal = y ↔ x = ↑y := by
  constructor
  · intro h1
    refine (toNNReal_eq_toNNReal_iff' hx ?_).mp h1
    exact coe_ne_top
  · intro h1
    subst h1
    simp only [toNNReal_coe]

theorem toReal_eq_coe_iff (x : ℝ≥0∞) (y : ℝ) (hx : x ≠ ∞)(hy : 0 ≤ y) :
    x.toReal = y ↔ x = y.toNNReal := by
  constructor
  · intro h1
    subst h1
    simp_all only [ne_eq, toReal_nonneg, toNNReal_toReal_eq, not_false_eq_true, coe_toNNReal]
  · intro h1
    subst h1
    simp_all only [ne_eq, coe_ne_top, not_false_eq_true, coe_toReal, Real.coe_toNNReal',
      sup_eq_left]

/-- Lemma for conversions between ENNReal and Real -/
theorem toReal_eq_ofReal_iff' (x : ℝ≥0∞) (y : ℝ) (hx : x ≠ ∞) (hy : 0 ≤ y) :
    x.toReal = y ↔ x = ENNReal.ofReal y := by
  constructor
  · intro h
    -- Use the fact that ofReal ∘ toReal = id for finite ENNReal
    rw [← h]
    exact (ENNReal.ofReal_toReal hx).symm
  · intro h
    -- Use the fact that toReal ∘ ofReal = id for nonnegative reals
    rw [h, ENNReal.toReal_ofReal hy]

theorem toReal_eq_coe_toReal_iff (x : ℝ≥0∞) (y : ℝ≥0) (hx : x ≠ ∞) :
    x.toReal = y.toReal ↔ x = ↑y := by
  simp_all only [ne_eq]
  constructor
  · intro a
    refine (toReal_eq_toReal hx ?_).mp a
    exact coe_ne_top
  · intro a
    subst a
    simp_all only [coe_ne_top, not_false_eq_true, coe_toReal]

end ENNReal

/-! ### PMF Equality and Utility Lemmas -/
namespace PMF

lemma ne_top_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) : x ≠ ⊤ := by
  refine Ne.intro (fun ht => ?_)
  subst ht
  simp_all only [top_le_iff, one_ne_top]

lemma coe_le_infty {α : Type*} (p : PMF α) (a : α) : p a < ⊤ := by
  exact PMF.apply_lt_top p a

theorem eq_iff_eval_toReal_eq {α : Type*} (p q : PMF α) :
  p = q ↔ ∀ a, (p a).toReal = (q a).toReal :=
by
  constructor
  · intro h a
    rw [h]
  · intro h
    ext a
    have hp : p a ≠ ⊤ := PMF.apply_ne_top p a
    have hq : q a ≠ ⊤ := PMF.apply_ne_top q a
    rw [← ENNReal.toReal_eq_toReal_iff' hp hq]
    exact h a

theorem apply_eq_iff_toReal_eq {α : Type*} (p q : PMF α) (a : α) :
    p a = q a ↔ (p a).toReal = (q a).toReal := by
  have hp : p a ≠ ⊤ := PMF.apply_ne_top p a
  have hq : q a ≠ ⊤ := PMF.apply_ne_top q a
  exact (ENNReal.toReal_eq_toReal_iff' hp hq).symm

theorem apply_toReal_eq {α : Type*} (p : PMF α) (a : α) (x : ℝ≥0∞) :
    p a = x ↔ (p a).toReal = (x).toReal ∧ x ≠ ⊤ := by
    have hp : p a ≠ ⊤ := PMF.apply_ne_top p a
    constructor <;> intro h1
    · have hx : x ≠ ⊤ := by exact Ne.symm (ne_of_ne_of_eq (id (Ne.symm hp)) h1)
      exact ⟨congrArg ENNReal.toReal h1, hx⟩
    · exact (toReal_eq_toReal_iff' hp h1.right).mp h1.left


universe u
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
-- /--
-- If the preimage of `b` under `f` is a unique element `a`, then the probability
-- of `b` under the mapped PMF is just the probability of `a` under the original PMF.
-- -/
-- theorem map_apply_of_exists_unique {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β} {p : PMF α} {b : β}
--     (h_ex_unique : ∃! a, f a = b) :
--     (map f p) b = p (h_ex_unique.exists.choose) := by
--   rw [map_apply, tsum_fintype]
--   let ⟨a, ⟨ha, ha_unique⟩⟩ := h_ex_unique
--   simp at ha ha_unique
--   -- We rewrite the sum to be the single term at `a_unique`.
--   -- This generates two side goals: proving other terms are zero, and that `a_unique` is in the set.
--   have image_iff (x : α) : b = f x ↔ a = x := by
--     constructor <;> intro hx
--     exact (ha_unique x hx.symm).symm
--     apply Eq.symm
--     rw [hx] at ha
--     exact ha
--   -- have : ∀ b₁, (if b = f b₁ then p b₁ else 0) = (if a = b₁ then p b₁ else 0) { intro b₁, rw [image_iff b₁], },
--   -- refine Finset.sum_congr
--   have test (b_1 : α) : (@ite ℝ≥0∞ (b = f b_1) (Classical.propDecidable (b = f b_1)) (p b_1) 0 : ℝ≥0) =
--     (@ite ℝ≥0 (a = b_1) (Classical.propDecidable (b = f b_1)) (p b_1) 0 : ℝ≥0) := by sorry

--   sorry -- Finset.sum_eq_single]
--   sorry
--   · -- Goal 1: Prove that for all other elements `a' ≠ a_unique`, the term is zero.
--     intro a' _ h_ne
--     -- For `a' ≠ a_unique`, we have `f a' ≠ b` by uniqueness, so the `if` is false.
--     simp only [if_neg]
--     intro h_eq_b -- Assume `b = f a'` for contradiction.
--     -- By uniqueness, `a'` must be `a_unique`, which contradicts `h_ne`.
--     exact h_ne (h_ex_unique.unique a' a_unique h_eq_b.symm h_ex_unique.exists.choose_spec)
--   · -- Goal 2: Prove that `a_unique` is in `Finset.univ`. This is always true.
--     simp
--   · -- After rewriting, the main goal is to show the term for `a_unique` equals the RHS.
--     -- This is true because `f a_unique = b`.
--     simp [h_ex_unique.exists.choose_spec]

-- /--
-- If the preimage of `b` under `f` is empty, then the probability of `b` under the
-- mapped PMF is zero.
-- -/
-- theorem map_apply_of_not_exists {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β} {p : PMF α} {b : β}
--     (h_not_ex : ¬∃ a, f a = b) :
--     (map f p) b = 0 := by
--   rw [map_apply, tsum_fintype]
--   -- We show that every term in the sum is zero.
--   apply Finset.sum_eq_zero
--   intro a _
--   -- The `if` condition `b = f a` is always false.
--   simp only [if_neg]
--   intro h_eq_b -- Assume `b = f a` for contradiction.
--   exact h_not_ex ⟨a, h_eq_b.symm⟩



end PMF

/-! ### Fin Arithmetic and Successor/Predecessor Relations -/
namespace Fin

@[simp]
theorem last_ne_castSucc {n : ℕ} (x : Fin (n + 1)) :
    Fin.last (n + 1) ≠ x.castSucc := by
  -- flip to match `castSucc_ne_last`
  rw [ne_comm]
  exact castSucc_ne_last x

@[simp]
theorem last_eq_castSucc_iff {n : ℕ} (x : Fin (n + 1)) :
    Fin.last (n + 1) = x.castSucc ↔ False := by
  exact ⟨fun h => (last_ne_castSucc (n := n) x) h, False.elim⟩

@[simp]
theorem last_eq_succ_iff {n : ℕ} (x : Fin (n + 1)) :
    Fin.last (n + 1) = x.succ ↔ Fin.last n = x := by
  simpa [eq_comm] using Fin.succ_eq_last_succ (n := n) (i := x)

@[simp]
theorem succ_eq_last_iff {n : ℕ} (x : Fin (n + 1)) :
    x.succ = Fin.last (n + 1) ↔ x = Fin.last n := by
  simp only [Fin.succ_eq_last_succ, Nat.succ_eq_add_one]

@[simp]
theorem succ_eq_zero_iff {n : ℕ} (x : Fin (n + 1)) :
    x.succ = 0 ↔ False := by simp only [succ_ne_zero]

@[simp]
theorem zero_eq_succ_iff {n : ℕ} (x : Fin (n + 1)) :
    0 = x.succ ↔ False := iff_false_intro (not_eq_of_beq_eq_false rfl)

@[simp]
theorem zero_eq_castSucc_iff {n : ℕ} (a : Fin (n + 1)) :
  (0 : Fin (n + 2)) = a.castSucc ↔ a = 0 := by
  cases a using Fin.cases with
  | zero => simp only [castSucc_zero]
  | succ a => simp only [castSucc_succ, zero_eq_succ_iff, succ_ne_zero]

/-- Clean equivalence for castSucc using the true inverses. -/
@[simp]
theorem eq_castSucc_iff_castPred_eq {n : ℕ}
    {x : Fin (n + 2)} (hx' : x ≠ Fin.last (n + 1)) (a : Fin (n + 1)) :
    x = a.castSucc ↔ Fin.castPred x hx' = a := by
  constructor
  · intro h; subst h
    -- `castPred (a.castSucc) _ = a`, the side condition is `a.castSucc ≠ last`
    simp only [castPred_castSucc]
  · intro h
    -- apply `castSucc` to both sides
    have := congrArg Fin.castSucc h
    -- `castSucc (castPred x hx') = x`
    simpa using this

/--
The preimage of `x` under `Fin.succ` is `{x - 1}` if `x > 0`, and empty otherwise.
This lemma establishes a unique predecessor `a` such that `a.succ = x`.
-/
@[simp] theorem exists_unique_succ_eq {n : ℕ} (x : Fin (n + 2)) :
    (∃! a : Fin (n + 1), a.succ = x) ↔ 0 < x := by
  constructor
  · rintro ⟨a, _, _⟩; subst x; exact Fin.succ_pos a
  · intro hx
    have hx' : x ≠ 0 := Ne.symm (Fin.ne_of_lt hx)
    use x.pred hx'
    simp only [succ_pred, true_and]
    intro y hy
    have h1 := (@pred_eq_iff_eq_succ (n+1) x hx' y)
    apply Eq.symm
    apply h1.mpr
    exact id (Eq.symm hy)

/--
The preimage of `x` under `Fin.castSucc` is `{Fin.castPred x}` if `x` is not the last
element, and empty otherwise. This lemma establishes a unique predecessor `a` such
that `a.castSucc = x`.
-/
@[simp] theorem exists_unique_castSucc_eq {n : ℕ} (x : Fin (n + 2)) :
    (∃! a : Fin (n + 1), a.castSucc = x) ↔ x < Fin.last (n + 1) := by
  constructor
  · rintro ⟨a, ha, _⟩; subst x; exact Fin.castSucc_lt_last a
  · intro hx
    apply Fin.ne_of_lt at hx
    use Fin.castPred x hx
    simp [Fin.castSucc_castPred _ hx]
    intro y hy
    have h1 := (Fin.eq_castSucc_iff_castPred_eq hx y)
    apply Eq.symm
    rw [← h1, hy]

@[simp] theorem eq_succ_iff_pred_eq {n : ℕ} (x : Fin (n + 2)) (a : Fin (n+1)) (hx0 : x ≠ 0): x = a.succ ↔ x.pred hx0 = a := by
  exact Iff.symm (pred_eq_iff_eq_succ hx0)

end Fin

/-! ### PMF-specific ENNReal Lemmas -/
namespace ENNReal

@[simp] lemma coe_ne_top' (p : ℝ≥0) : (p : ℝ≥0∞) ≠ ⊤ := by simp only [ne_eq,
  coe_ne_top, not_false_eq_true]

/-- Subtracting from a finite number (here `1`) cannot produce `⊤`. -/
@[simp] lemma one_sub_ne_top (x : ℝ≥0∞) : 1 - x ≠ ⊤ := by
  -- general `sub_ne_top` only needs the left term to be finite
  simp only [ne_eq, sub_eq_top_iff, one_ne_top, false_and, not_false_eq_true]

/-- Specialization for NNReal coefficients used throughout this file. -/
@[simp] lemma one_sub_coe_ne_top (p : ℝ≥0) : (1 - (p : ℝ≥0∞)) ≠ ⊤ := by simp only [ne_eq,
  one_sub_ne_top (↑p), not_false_eq_true]

@[simp] lemma toReal_coe_nnreal (p : ℝ≥0) :
  (ENNReal.toReal (p : ℝ≥0∞) : ℝ) = p := by
  simp only [coe_toReal]

@[simp] lemma toReal_one_sub_coe (p : ℝ≥0) (h : p ≤ 1) :
  (ENNReal.toReal (1 - (p : ℝ≥0∞)) : ℝ) = 1 - (p : ℝ) := by
  have hp : (p : ℝ) ≤ 1 := by exact_mod_cast h
  have h0 : 0 ≤ (1 - (p : ℝ)) := sub_nonneg_of_le hp
  have : (1 - (p : ℝ≥0∞)) = ENNReal.ofReal (1 - (p : ℝ)) := by rfl
  simp only [this, h0, toReal_ofReal]

end ENNReal

lemma PMF.mul_apply_ne_top_left {α : Type*}
    (c : ℝ≥0∞) (q : PMF α) (a : α) (hc : c ≠ ⊤) :
    c * q a ≠ ⊤ :=
  mul_ne_top hc (PMF.apply_ne_top q a)

/-- Push `toReal` through a linear combination of two mapped PMFs. -/
lemma PMF.toReal_add_scaled_maps {α β : Type*}
    (c d : ℝ≥0∞) (p q : PMF α) (f g : α → β) (b : β)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    (c * (PMF.map f p) b + d * (PMF.map g q) b).toReal
      = c.toReal * (PMF.map f p b).toReal
        + d.toReal * (PMF.map g q b).toReal := by
  have hx : c * (PMF.map f p) b ≠ ⊤ := PMF.mul_apply_ne_top_left c (PMF.map f p) b hc
  have hy : d * (PMF.map g q) b ≠ ⊤ := PMF.mul_apply_ne_top_left d (PMF.map g q) b hd
  -- First split the sum, then split the products
  simp_rw [ENNReal.toReal_add hx hy, ENNReal.toReal_mul]

end HelperLemmas

/-! ## 3. Main Theorems -/

/-! ### Application Lemmas -/
section ApplicationLemmas

/-- The value of `binomMathlib` at a point (as ℝ≥0∞). -/
theorem binomMathlib_apply (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    (binomMathlib p h n) k = p^(k : ℕ) * (1-p)^(n - k : ℕ) * (n.choose k : ℕ) := by rfl

/-- The value of `binomMathlib` at a point (as ℝ≥0∞), then coerced to ℝ. -/
theorem binomMathlib_apply_toReal' (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    ((binomMathlib p h n) k).toReal = (p^(k : ℕ) * (1-p)^(n - k : ℕ) * (n.choose k : ℕ)).toReal := by rfl

/-- The value of `binomMathlib` at a point (as ℝ). -/
theorem binomMathlib_apply_toReal (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    ((binomMathlib p h n) k).toReal = p^(k : ℕ) * (1-p)^(n - k : ℕ) * (n.choose k : ℕ) := by
    rw [binomMathlib_apply_toReal']
    field_simp

end ApplicationLemmas

/-! ### Recurrence Relations -/
section RecurrenceRelations

/-- Recurrence for `binomRecursive` -/
theorem binomRecursive_recurrence (p : ℝ≥0∞)(h : p ≤ 1) (m : ℕ) (x : Fin (m+2)) :
  binomRecursive p h (m+1) x =
    (1 - p) * (PMF.map Fin.castSucc (binomRecursive p h m)) x +
    p * (PMF.map Fin.succ (binomRecursive p h m)) x := by
  simp [binomRecursive, Bind.bind, Pure.pure, tsum_fintype, cond_true, cond_false, add_comm]
  norm_cast

/-- The probability of `n+1` successes in `n+1` trials is `p^(n+1)`. -/
theorem binomMathlib_apply_last (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) :
    binomMathlib p h (n + 1) (Fin.last (n + 1)) = p ^ (n + 1) := by
  simp only [binomMathlib_apply, Fin.val_last, tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]

theorem binomMathlib_apply_zero (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) :
    binomMathlib p h n 0 = (1-p)^n := by
    simp [binomMathlib_apply]

/-- Recurrence for `binomMathlib` (Pascal's identity, as ℝ) -/
theorem binomMathlib_apply_toReal_recurrence (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) (x : Fin (n + 2))
    (hxgt : 0 < x) (hxlt : x < Fin.last (n + 1)) :
    (binomMathlib p h (n+1) x).toReal =
    p * p^(x-1 : ℕ) * (1-p)^(n - (x-1): ℕ) * (n.choose (x-1) : ℕ)
    + (1-p) * p^(x : ℕ) * (1-p)^(n - x: ℕ) * (n.choose x : ℕ) := by
    rw [binomMathlib_apply_toReal, Nat.choose_succ_left n x hxgt]
    simp only [Nat.cast_add, left_distrib]
    have hx0 : (x : ℕ) ≠ 0 :=  Nat.ne_zero_of_lt hxgt
    simp [mul_pow_sub_one hx0]
    have h1 : (n + 1 - ↑x) = (n - ↑x + 1) := by omega
    congr 2
    · grind
    · rw [h1]
      grind [pow_succ]


/-- Recurrence for `binomMathlib` (Pascal's identity, as PMF) -/
theorem binomMathlib_toReal_recurrence (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) (x : Fin (n + 2))
    (hx : x < Fin.last (n + 1)):
    (binomMathlib p h (n + 1) x).toReal =
      p * (PMF.map Fin.succ (binomMathlib p h n) x).toReal +
      (1 - p) * (PMF.map Fin.castSucc (binomMathlib p h n) x).toReal := by
      by_cases hx0 : 0 < x
      · rw [binomMathlib_apply_toReal_recurrence _ _ _ _ hx0 hx]
        -- rw [PMF.map_apply_eq_if_unique (exists_unique_castSucc_eq x |>.mpr hx)]
        simp [binomMathlib_apply, tsum_fintype]
        have hx0' : x ≠ 0 := by exact Ne.symm (Fin.ne_of_lt hx0)
        have hx' : x ≠ Fin.last (n + 1) := by exact Fin.ne_last_of_lt hx
        simp_rw [Fin.eq_succ_iff_pred_eq _ _ hx0',
                Fin.eq_castSucc_iff_castPred_eq hx' _]  -- Fin arithmetics
        simp
        have h3 : (@HSub.hSub ℕ ℕ ℕ instHSub (↑x) 1 : ℕ) = (@Fin.val (n + 1 + 1) (x - 1) : ℕ) := by
          refine Eq.symm (Fin.val_sub_one_of_ne_zero ?_)
          exact Ne.symm (Fin.ne_of_lt hx0)
        rw [ENNReal.toReal_one_sub_coe p h, h3]
        simp [mul_assoc]
      · have hx0' : x = 0 := by simpa using hx0
        subst hx0'
        simp [tsum_fintype, binomMathlib_apply_zero, pow_succ'] -- Fin arithmetics
        left
        exact toReal_one_sub_coe p h

end RecurrenceRelations

/-! ### Equivalence of Definitions -/
section Equivalence
open PMF

/-- Equivalence of `binomMathlib` and `binomRecursive`. -/
theorem binomMathlib_eq_binomRecursive (p : ℝ≥0) (h : p ≤ 1) (n : ℕ) :
  binomMathlib p h n = binomRecursive ↑p (ENNReal.coe_le_coe.mpr h) n := by
  induction n with
  | zero =>
    ext x
    fin_cases x
    simp [binomMathlib, binomRecursive]
  | succ n ih =>
    ext x
    -- We split the proof by cases on `x`.
    by_cases hx : x < Fin.last (n + 1)
    -- Case 1: `x` is not the last element.
    · rw [apply_eq_iff_toReal_eq _ _ ]
      rw [binomRecursive_recurrence _ _ n x]
      rw [binomMathlib_toReal_recurrence p h n x hx]
      rw [←ih]
      -- push `toReal` through + and * in one shot
      have := PMF.toReal_add_scaled_maps
        (c := 1 - (↑p : ℝ≥0∞)) (d := (↑p : ℝ≥0∞))
        (p := binomMathlib p h n) (q := binomMathlib p h n)
        (f := Fin.castSucc) (g := Fin.succ) (b := x)
        (hc := ENNReal.one_sub_coe_ne_top p) (hd := ENNReal.coe_ne_top' p)
      -- rewrite coefficients to ℝ
      -- and commute the sum to match the target
      simp_rw [this, ENNReal.toReal_one_sub_coe p h, ENNReal.toReal_coe_nnreal p, add_comm]
  -- Case 2: `x` is the last element.
    · apply Fin.eq_last_of_not_lt at hx
      subst x
      rw [binomMathlib_apply_last, binomRecursive]
      simp [Bind.bind, Pure.pure, tsum_fintype] -- Fin arithmetics
      rw [←ih]
      simp [binomMathlib_apply, pow_succ']

end Equivalence

/-! ## 5. TODOs and Plan for Completing Proofs

### Outstanding Lemmas and Proofs

- [x] Complete the last case in `binomMathlib_eq_binomRecursive`.
- [x] Complete the proof of `binomMathlib_apply_toReal_recurrence`.
- [x] Generalize the Fin-sum simplification “haves” from the equivalence proof into reusable lemmas and reuse them in `binomMathlib_toReal_recurrence`
- [x] write some sort of simp-set or so for converstion of (term with +,* ).toReal = +,* terms.toReal
- [x] make the `binomMathlib_eq_binomRecursive` more beautiful with the generalized lemmas and the simp set from prev. task
  - aka: Package side-condition helpers so `toReal_add`/`toReal_mul` apply directly (discharge `≠ ⊤` using `mul_ne_top`, `PMF.apply_ne_top`).
- [x] Complete the proof of `binomMathlib_toReal_recurrence`.
    - `Fin.last (n+1) = x.succ ↔ x = Fin.last n` and `Fin.last (n+1) = x.castSucc ↔ False`.
    - Collapse singleton ite-sums via `Finset.sum_eq_single` and show zero-sums via `Fin.castSucc_lt_last.ne`.
- [ ] Investigate a linter/diagnostic for “same render, different term” in InfoView (see `Binomial.lean:258–260`); copied that snippet into `BA/diary.md` and track this as a future tool idea.

### Plan for Completing `binomMathlib_eq_binomRecursive`

1. Finish the helper lemmas for ENNReal/NNReal/Real extract the have statemens as lemmas from the `binomMathlib_eq_binomRecursive` proof.
2. Extract and reuse the generalized lemmas in both recurrence and equivalence proofs.
3. Prove the recurrence for `binomMathlib` (`binomMathlib_toReal_recurrence`) for all cases.

Keep notes and TODOs in place as reminders for unfinished parts.
-/
