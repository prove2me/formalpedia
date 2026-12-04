-- Prove2me | Theorems.hex_07.hex_0f.Thm_GlobalTheory_BallSum_norm_lminor_Gw_ge
-- name    : GlobalTheory.BallSum.norm_lminor_Gw_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:58.810087+00:00
-- url     : https://prove2.me/theorems/070f16d4-17f3-54c6-b2c5-c36c158b8525
-- title:
--   Ball Sum: norm lminor Gw ge
-- statement:
--   The Ball Sum construction uses the norm lminor Gw ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumKernelBallMeasureLeIntegral.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumKernelBallMeasureLeIntegral.lean#L18-L35

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumExpPotentialUniformBound
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBoundsStatement
import Definitions.hex_76.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLeStatement
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumKernelBallMeasureLeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.BallSum
open ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.BallSum.norm_lminor_Gw_ge (X : Data E r) (w : V (nd X)) (τ : X.Ψ) (hw : 3 * (r : ℝ) * ‖w‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ r ≤ ‖lminor (Gw X w τ) (i0 X)‖ := by sorry
