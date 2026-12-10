-- Prove2me | Theorems.hex_14.hex_d9.Thm_GlobalTheory_T_pointwiseBound_discreteSeries_coefficients
-- name    : GlobalTheory.T.pointwiseBound_discreteSeries_coefficients
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:49:35.001703+00:00
-- url     : https://prove2.me/theorems/14d9880f-c971-524a-8adf-14ffd0e90734
-- title:
--   T: pointwise Bound discrete Series coefficients
-- statement:
--   The T construction uses the pointwise Bound discrete Series coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointwiseBoundDiscreteSeriesCoefficientsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointwiseBoundDiscreteSeriesCoefficientsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficients
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_06.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pointwiseBound_discreteSeries_coefficients : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → ThmBpDS := by sorry
