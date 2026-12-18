-- Prove2me | Theorems.hex_02.hex_7b.Thm_ScreeningTollsDamages_lemma_5
-- name    : ScreeningTollsDamages.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:31.225038+00:00
-- url     : https://prove2.me/theorems/027b8fd7-a58a-52e6-9863-237e667ab188
-- title:
--   Lemma 5 — under the conditions of Theorem 1 the welfare-maximizing boundary is linear
-- statement:
--   Under the conditions of Theorem 1 (Assumptions 1 and 2, $s_A, s_B > 0$, $s_A + s_B \le 1$, and the anti-hazard-rate condition), every welfare-maximizing mechanism ($\gamma = 0$) among the feasible mechanisms that allocate positive masses of both goods has a boundary $z^* : [\underline a^*, \bar a^*] \to [\underline b^*, \bar b^*]$, and $z^*$ is linear (affine).
--
--   Differences from the source:
--   - reading: the welfare-maximizing mechanism, among mechanisms that allocate positive masses of both goods, features a linear boundary z* : [a̲*, ā*] → [b̲*, b̄*] → every maximizer of welfare (γ = 0) among feasible Assumption-2 mechanisms allocating positive masses of both goods has a boundary, and it is affine on its domain; reason: existence of a maximizer is not presupposed; 'the conditions of Theorem 1' are Assumptions 1-2, s_A, s_B > 0, s_A + s_B ≤ 1 and the anti-hazard-rate condition
--   - reading: for each ratio at least one of the two monotonicities is strict → each ratio is strictly increasing in its own variable for every value of the other, or strictly increasing in the conditioning variable for every positive value of its own variable; reason: at a = 0 the ratio ∫_0^a f(t,b) dt / f(a,b) equals 0 for every b (likewise at b = 0 for the other ratio), so strictness in the conditioning variable cannot hold on that slice; the independent case (p. 15) and Example 2 (Appendix D.2) are instances of this reading
--   - encoding: F with Lipschitz density f; conditional inverse anti-hazard rates F_{A|B}(a|b)/f_{A|B}(a|b), F_{B|A}(b|a)/f_{B|A}(b|a) → the measure with density f on [0,1]² (Lipschitz for the max-norm); ∫_0^a f(t,b) dt / f(a,b) and ∫_0^b f(a,t) dt / f(a,b); reason: f_{A|B}(a|b) = f(a,b)/f_B(b) and F_{A|B}(a|b) = ∫_0^a f(t,b) dt / f_B(b), so the positive marginal cancels; Lipschitz continuity does not depend on the norm of ℝ²
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 5, p. 24

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

namespace ScreeningTollsDamages

open Mechanism

/-- **Lemma 5** (arXiv:2508.04456v6, Lemma 5, p. 24). Under the conditions of Theorem 1, the
welfare-maximizing mechanism, among mechanisms that allocate positive masses of both goods,
features a linear boundary `z^* : [a̲^*, ā^*] → [b̲^*, b̄^*]`.

**Formalization Note** Conditions of Theorem 1: Assumption 1 (density `f`), Assumption 2,
`s_A, s_B > 0`, `s_A + s_B ≤ 1`, and the anti-hazard-rate condition. "Welfare-maximizing" is the
objective with `γ = 0`; the class is the feasible Assumption-2 mechanisms allocating positive
masses of both goods. Stated for every such maximizer: its boundary exists and is affine on its
domain. -/
theorem lemma_5 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (hAH : AntiHazardCondition f) (M : Mechanism)
    (hM : IsOptimalIn (fun M => Assumption2 1 M ∧ PosMasses (densityMeasure 1 f) (typeSquare 1) M)
      (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) 0 M) :
    ∃ (ahi bhi : ℝ) (z : ℝ → ℝ), IsBoundaryOf M ahi bhi z ∧
      ∃ s t : ℝ, ∀ a ∈ Set.Icc (cutA M) ahi, z a = s * a + t := by sorry

end ScreeningTollsDamages
