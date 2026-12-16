-- Prove2me | solution 1 for GlobalTheory.T.covering_rationality_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:35.024346+00:00
-- url     : https://prove2.me/submissions/83ee74a9-d8ae-4bfc-a596-cbc6723e192d

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCoverBound
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_23.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCoverBoundStatement
import Definitions.hex_04.hex_dd.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringRationalOfLocalTraces
import Theorems.hex_27.hex_49.Thm_GlobalTheory_CovTop_covering_rational_of_local_traces
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → GlobalTheory.CovTop.Rat := by
  first | exact @_root_.GlobalTheory.CovTop.covering_rational_of_local_traces | exact _root_.GlobalTheory.CovTop.covering_rational_of_local_traces | (intros; apply _root_.GlobalTheory.CovTop.covering_rational_of_local_traces <;> assumption)
end _root_.GlobalTheory.T
