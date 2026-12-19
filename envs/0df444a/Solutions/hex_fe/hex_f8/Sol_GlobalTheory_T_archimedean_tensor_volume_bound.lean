-- Prove2me | solution 1 for GlobalTheory.T.archimedean_tensor_volume_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:44:14.383657+00:00
-- url     : https://prove2.me/submissions/baf7dbb8-da6b-418d-bb8f-4f6840aaf7cb

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_4b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundOfHyp
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundOfPublishedInputsStatement
import Definitions.hex_43.hex_53.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ArchimedeanTensorVolumeCoefficient
import Theorems.hex_38.hex_bb.Thm_GlobalTheory_ArchTens_VolSize_archimedean_tensor_volume_coefficient
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ArchTens
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → BigC fun _ ch C _ => CoefAt ch C := by
  first | exact @_root_.GlobalTheory.ArchTens.VolSize.archimedean_tensor_volume_coefficient | exact _root_.GlobalTheory.ArchTens.VolSize.archimedean_tensor_volume_coefficient | (intros; apply _root_.GlobalTheory.ArchTens.VolSize.archimedean_tensor_volume_coefficient <;> assumption)
end _root_.GlobalTheory.T
