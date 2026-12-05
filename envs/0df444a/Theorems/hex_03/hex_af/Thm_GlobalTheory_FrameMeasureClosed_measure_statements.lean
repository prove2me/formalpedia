-- Prove2me | Theorems.hex_03.hex_af.Thm_GlobalTheory_FrameMeasureClosed_measure_statements
-- name    : GlobalTheory.FrameMeasureClosed.measure_statements
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:09:56.815574+00:00
-- url     : https://prove2.me/theorems/03af7441-7ae8-525e-a7d1-8bd6c45394c2
-- title:
--   Frame Measure Closed: measure statements
-- statement:
--   The Frame Measure Closed construction uses the measure statements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MeasureStatements.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MeasureStatements.lean#L34-L37

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_b1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetOfBlockTriangularInjective
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetMulStrictLowerEqOne
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableAtAdjugate
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ChangeDifferentiableOn
import Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLeOfSection
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralImageLeConst
import Definitions.hex_84.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetBorSat
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameMeasureClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FrameMeasureClosed.measure_statements :
    (KapGGStatement (E := E)) ∧ (MeasInvStatement (E := E)) ∧ (FrameMeasStatement (E := E)) ∧
      (ExtFStatement (E := E)) := by sorry
