-- Prove2me | Theorems.hex_23.hex_ca.Thm_IncompatRoI_proposition_2
-- name    : IncompatRoI.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:31.35399+00:00
-- url     : https://prove2.me/theorems/23cae36c-4a55-53eb-9bd6-99b952c7b652
-- title:
--   Proposition 2 — $R(\{\mathrm{id}\}_{i=1}^n)=(n-1)(d-1)/(n+d-1)$
-- statement:
--   Let $A$ be a $d$-dimensional system, $n\ge2$, and let $A_1,\dots,A_n$ be systems of the same dimension as $A$. Then
--   $$R(\{\mathrm{id}_{A\to A_i}\}_{i=1}^n)=\frac{(n-1)(d-1)}{n+d-1}.$$
--
--   For $n=2$ this is $(d-1)/(d+1)$. Together with Proposition 3 it shows that the upper bound of Theorem 1 is attained by identity channels.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: A d-dimensional, A_i systems of the same dimension as A → every A_i is a copy of A (the family `idFamily A n`), d = `Fintype.card A`; reason: a system of dimension d is determined up to isomorphism by d, and id_{A→A_i} is the identity under that identification
--   - encoding: R defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
-- source:
--   arXiv:2605.11924v3, Proposition 2, p. 5

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Proposition 2**, p. 5 (Eq. (4)). For a `d`-dimensional system `A` and
`n ≥ 2` copies `A_i` of it: `R({id_{A→A_i}}_{i=1}^n) = (n - 1)(d - 1)/(n + d - 1)`. -/
theorem proposition_2 (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (hn : 2 ≤ n) :
    RoI (idFamily A n) =
      ((n : ℝ) - 1) * ((Fintype.card A : ℝ) - 1) / ((n : ℝ) + Fintype.card A - 1) := by sorry

end IncompatRoI
