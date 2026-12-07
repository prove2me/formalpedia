-- Prove2me | Theorems.hex_07.hex_a3.Thm_IncompatRoI_proposition_3
-- name    : IncompatRoI.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:34.641551+00:00
-- url     : https://prove2.me/theorems/07a3ccac-49cf-5c0a-a9a5-e5bc1cc89756
-- title:
--   Proposition 3 — $E(\{\mathrm{id}\}_{i=1}^n)=2(n-1)(d-1)/d$, attained by the symmetric cloner
-- statement:
--   Let $A$ be a $d$-dimensional system, $n\ge2$, and let $A_1,\dots,A_n$ be systems of the same dimension as $A$. Then:
--   1. the minimum total error is
--   $$E(\{\mathrm{id}_{A\to A_i}\}_{i=1}^n)=\frac{2(n-1)(d-1)}{d};$$
--   2. it is achieved by the optimal symmetric universal cloner: there is a channel $\Theta\in\mathcal C(A\to A_1\cdots A_n)$ every marginal of which equals $C=\eta\,\mathrm{id}+(1-\eta)D$ with $\eta=\frac{n+d}{n(d+1)}$ and $D(X)=\mathrm{Tr}[X]1/d$ (Eq. (5)), and whose total error $\sum_i\|\mathrm{id}-\mathrm{Tr}_{A_{j\ne i}}\circ\Theta\|_\diamond$ equals $2(n-1)(d-1)/d$.
--
--   This identifies the optimal approximate broadcasting of a quantum system with universal cloning.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: A d-dimensional, A_i systems of the same dimension as A → every A_i is a copy of A (the family `idFamily A n`), d = `Fintype.card A`; reason: a system of dimension d is determined up to isomorphism by d, and id_{A→A_i} is the identity under that identification
--   - encoding: E defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - encoding: "achieved by the optimal symmetric universal cloner whose marginal channels are given by Eq. (5)" → ∃ a channel Θ whose every marginal equals the channel of Eq. (5) and whose total error equals 2(n−1)(d−1)/d; reason: the cloner is identified by its marginals, which are all the total error depends on
-- source:
--   arXiv:2605.11924v3, Proposition 3, p. 6

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Proposition 3**, p. 6 (Eq. (6)). For a `d`-dimensional system `A` and
`n ≥ 2` copies `A_i` of it: `E({id_{A→A_i}}_{i=1}^n) = 2(n - 1)(d - 1)/d`, and this is achieved by
the optimal symmetric universal cloner: a joint channel all of whose marginals are
`C = η id + (1 - η) D` (Eq. (5)) and whose total error is `2(n - 1)(d - 1)/d`. -/
theorem proposition_3 (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (hn : 2 ≤ n) :
    minTotalError (idFamily A n) =
        2 * ((n : ℝ) - 1) * ((Fintype.card A : ℝ) - 1) / (Fintype.card A : ℝ) ∧
      ∃ Θ : Matrix A A ℂ →ₗ[ℂ]
          Matrix ((j : Fin n) → (fun _ : Fin n => A) j) ((j : Fin n) → (fun _ : Fin n => A) j) ℂ,
        IsChannel Θ ∧ (∀ i, marginal i Θ = clonerMarginal A n) ∧
          ∑ i, diamondNorm (idFamily A n i - marginal i Θ) =
            2 * ((n : ℝ) - 1) * ((Fintype.card A : ℝ) - 1) / (Fintype.card A : ℝ) := by sorry

end IncompatRoI
