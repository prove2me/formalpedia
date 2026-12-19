-- Prove2me | solution 1 for GlobalTheory.T.sum_size_finite_top_term_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:41:09.832485+00:00
-- url     : https://prove2.me/submissions/c78e1f4c-8372-4066-a4b9-5892e541f387

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_85.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTopOfDictionaryDepth
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_04.hex_2d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DivisorDecompositionOfLocalFactors
import Definitions.hex_f4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTopOfDictionaryDepthStatement
import Definitions.hex_19.hex_b6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FiniteTopTermIntegralBoundOfLocal
import Theorems.hex_23.hex_4f.Thm_GlobalTheory_SumSize_TopInt_finite_top_term_integral_bound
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
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → FinTopK := by
  first | exact @_root_.GlobalTheory.SumSize.TopInt.finite_top_term_integral_bound | exact _root_.GlobalTheory.SumSize.TopInt.finite_top_term_integral_bound | (intros; apply _root_.GlobalTheory.SumSize.TopInt.finite_top_term_integral_bound <;> assumption)
end _root_.GlobalTheory.T
