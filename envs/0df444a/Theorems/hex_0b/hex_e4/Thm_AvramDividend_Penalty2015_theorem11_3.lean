-- Prove2me | Theorems.hex_0b.hex_e4.Thm_AvramDividend_Penalty2015_theorem11_3
-- name    : AvramDividend.Penalty2015.theorem11_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:25:37.381779+00:00
-- url     : https://prove2.me/theorems/0be458c9-4b43-58d5-9575-04d866212922
-- title:
--   Theorem 11.3 (Optimal recursive multi-band policy)
-- statement:
--   The recursion, with restarts at finite accumulation levels as in Remark 11.2, produces a multi-band schedule. For each initial reserve there exists an admissible feedback policy with value equal to the limiting profile and the optimal dividend-penalty value.
--
--   The multi-band feedback rule includes the finite accumulation boundaries of completed runs.
--
--   The corrected recursive theorem is conditional on HasRecursiveSeparation, the analytically stated original mixed-reward separation at every unfinished prefix and finite limit. This premise is explicitly outstanding for general positive fees; it is not a claim of optimality. The well-founded real index covers successive finite accumulation points without a finite-depth restart restriction.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 11.3.

import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem theorem11_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hsep : HasRecursiveSeparation L q K W w) :
    ∃ R : BandRecursion, IsRecursiveBands L q K W w R ∧
      ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ, IsMultiBandPolicy L q K x R D ∧
        policyValue L .through q K x w D = optimalValue L .through q K w x ∧
        optimalValue L .through q K w x = recursiveProfile R x := by
  sorry

end AvramDividend.Penalty2015
