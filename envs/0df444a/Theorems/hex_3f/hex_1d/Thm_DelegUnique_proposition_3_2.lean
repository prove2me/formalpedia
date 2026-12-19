-- Prove2me | Theorems.hex_3f.hex_1d.Thm_DelegUnique_proposition_3_2
-- name    : DelegUnique.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:46.620513+00:00
-- url     : https://prove2.me/theorems/3f1d3e73-3709-5236-be49-820f753b1ed5
-- title:
--   Proposition 3.2 (corrected: in the converse, the profile a* is separated from every other profile by the σ-algebra) — measurable games affinely equivalent to enforcement games
-- statement:
--   Games with measurable action sets (product $\sigma$-algebra on profiles) and bounded measurable utilities; IRCP over probability measures with the sup–inf level.
--   (1) If $G$ is affinely equivalent to an enforcement game $H$ with self-enforcing profile $a^*$, then $\mathrm{IRCP}(G) = \{\delta_{a^*}\}$: $G$ has a unique IRCP, the pure profile $a^*$.
--   (2) If $G$ is symmetric with common action space $S$, each player has a maximin strategy, and $\mathrm{IRCP}(G) = \{\delta_{a^*}\}$ for a pure profile $a^*$ that the product $\sigma$-algebra separates from every other profile ($\delta_b \ne \delta_{a^*}$ for $b \ne a^*$), then $G$ is affinely equivalent to an enforcement game.
--
--   Differences from the source:
--   - correction: (2) for any measurable action set → (2) assumes that a* is separated from every other profile: δ_b ≠ δ_{a*} for every b ≠ a*; reason: without it (2) is false: one player, S = {x, y} with the trivial σ-algebra, u ≡ 0; every probability measure equals δ_x, so IRCP(G) = {δ_x}, there is a maximin strategy and G is symmetric, but an affinely equivalent v is constant, v(a*) = 0 forces v ≡ 0 and ∑ v(a) < 0 fails at a ≠ a*. The premise is also necessary: if some b ≠ a* has δ_b = δ_{a*}, every measurable v takes the same value at b and a*, so the enforcement inequality fails at one of them. The proof on pp. 36–37 uses exactly that a measure putting mass on a profile b ≠ a* differs from δ_{a*}. It holds whenever singletons are measurable (finite sets, Borel subsets of ℝ^d)
--   - reading: (1) 'it has a unique IRCP which is a pure action profile a*' → measIRCP u = {Measure.dirac a*} with a* the self-enforcing profile of H; reason: the proof on p. 36 identifies the unique IRCP as the a* of the enforcement game
--   - reading: (2) 'the converse is also true' → hypothesis measIRCP u = {Measure.dirac a*} for some pure a*, conclusion: ∃ enforcement v affinely equivalent to u; reason: the literal converse of (1); the proof starts 'Suppose that a* is the unique IRCP of G'
--   - reading: 'symmetric' (not defined in the paper) → common action space S and u_{σ(i)}(a ∘ σ⁻¹) = u_i(a) for every permutation σ (IsSymmetric); reason: the standard n-player definition, the one the proof uses (equal maximin levels, permuted profiles)
--   - encoding: IRCP sup–inf level sup_ν inf_{a_{-i}} ∫ u_i dν; 'maximin strategy' attains it → levels c guaranteed by probability measures ν on A_i against all pure a_{-i}; a maximin strategy guarantees every guaranteed level; reason: equivalent formulation of sup–inf and of attainment for bounded utilities
--   - encoding: distributions on A in the continuum setting → probability measures on the product σ-algebra, with an integrability clause that is automatic for bounded measurable utilities; reason: the convention of pp. 9 and 20
--   - generalization: the standing assumption |A_i| ≥ 2 (p. 7) → no lower bound on the size of the action sets; reason: the assumption only avoids trivialities; the Lean statement specializes to the source's case |A_i| ≥ 2
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Proposition 3.2, p. 16; proof in Appendix A, pp. 36–37

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
open MeasureTheory

namespace DelegUnique

/-- **Proposition 3.2** (arXiv:2602.21470v1, p. 16; proof in Appendix A, pp. 36–37). Games with
measurable action sets and bounded measurable utilities.
(1) If `G` is affinely equivalent to an enforcement game `H` with self-enforcing profile `a*`, then
`G` has a unique IRCP, the pure profile `a*`: `IRCP(G) = {δ_{a*}}`.
(2) If `G` is symmetric (common action space `S`), each player has a maximin strategy, and `G` has
a unique IRCP which is a pure profile `a*` that the product σ-algebra separates from every other
profile (`δ_b ≠ δ_{a*}` for `b ≠ a*`), then `G` is affinely equivalent to an enforcement game. -/
theorem proposition_3_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] {S : Type*} [MeasurableSpace S] :
    (∀ (u v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
        IsBoundedMeasurableGame u → IsEnforcementGame v aStar → AffEquiv u v →
          measIRCP u = {Measure.dirac aStar}) ∧
      ∀ (u : ι → (ι → S) → ℝ) (aStar : ι → S),
        IsBoundedMeasurableGame u → IsSymmetric u → (∀ i, ∃ ν : Measure S, IsMaximinStrategy u i ν) →
          measIRCP u = {Measure.dirac aStar} →
            (∀ b : ι → S, b ≠ aStar → Measure.dirac b ≠ Measure.dirac aStar) →
            ∃ (v : ι → (ι → S) → ℝ) (bStar : ι → S), IsEnforcementGame v bStar ∧ AffEquiv u v := by sorry

end DelegUnique
