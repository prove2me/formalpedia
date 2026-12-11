-- Prove2me | Theorems.hex_3d.hex_e6.Thm_Kyprianou_Ch09_sourceNoPositiveJumpsGivesNegativeTripletV1_clean2
-- name    : Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:38:54.994481+00:00
-- url     : https://prove2.me/theorems/3de6ee99-dfa6-5a68-ac56-fc93f85a0c7f
-- title:
--   Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean (clean re-publication, second generation)
-- statement:
--   If the jointly measurable everywhere càdlàg version of a real Lévy process has no positive jumps almost surely, the genuine jump measure has zero mass on the nonnegative half-line.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma. -- clean re-publication of Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1 (original proof by WillR, submission 15a2dd4b-25c0-494b-99a8-45bac9db542e); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean (original proof by WillR, submission 15a2dd4b-25c0-494b-99a8-45bac9db542e); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_d0.hex_f0.Thm_originalLevyGlobalIntrinsicJumpCountMeanV1_clean2
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- No positive jumps of an actual path force its genuine Lévy measure
to vanish on the nonnegative half-line. -/

theorem Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℝ≥0 → Ω → ℝ)
    (b : ℝ) (v : ℝ≥0) (ν : Measure ℝ)
    (hU : Kyprianou.Ch06.IsRealLevyProcess P U)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P U b v ν)
    (hc : ∀ w, ProbabilityTheory.IsCadlag (fun t => U t w))
    (hm : Measurable (fun z : ℝ≥0 × Ω => U z.1 z.2))
    (hJump : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t →
      ∀ l : ℝ, Tendsto (fun s => U s w) (𝓝[<] t) (𝓝 l) → U t w ≤ l) :
    ν (Ici (0 : ℝ)) = 0 := by sorry
