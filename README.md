# bachelor-monads-lean4

Clean copy of the Lean code for my bachelor thesis.

## Contents

- `LeanCode/Binomial.lean`: main Lean development for the binomial distribution
- `LeanCode.lean`: root module that re-exports the thesis development
- `thesis.pdf`: the published thesis PDF

## Build

From the repository root:

```bash
lake exe cache get
lake build LeanCode
```
