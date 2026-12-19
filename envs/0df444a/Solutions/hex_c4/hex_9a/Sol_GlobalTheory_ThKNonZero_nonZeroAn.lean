-- Prove2me | solution 1 for GlobalTheory.ThKNonZero.nonZeroAn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:51:39.310668+00:00
-- url     : https://prove2.me/submissions/4dea2e7f-2a71-4e3f-87d0-931f70b1d953

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_77.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerPropertiesStatement
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftAnisotropicStatement
import Definitions.hex_2d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroDualThetaLiftStatement
import Definitions.hex_b3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibilityStatement
import Definitions.hex_04.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleCompatibilityStatement
import Definitions.hex_8e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaLiftRelevantSpaceStatement
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaLiftRelevantStatement
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftSoTypeStatement
import Definitions.hex_97.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticNonvanishing
import Theorems.hex_ff.hex_50.Thm_GlobalTheory_ThKNonZero_partV
import Theorems.hex_d5.hex_72.Thm_P2M_GlobalTheory_ThKNonZero_partV__077b3df08095
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_27.hex_f1.Thm_GlobalTheory_T_exists_nonzero_theta_lift_so_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKNonZero
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThKNonZero
theorem _root_.solution (hK : KP) : NonZeroAn := by
  intro F E _ _ _ _ _ σ B a a' G X om om' h
  refine ⟨fun hp => partV hK _ F E σ B a a' G X om om' h hp rfl, fun hq => ?_⟩
  obtain ⟨Φ', hΦ', hne⟩ := partV' hK _ F E σ B a a' G X om om' h hq rfl
  exact GlobalTheory.T.exists_nonzero_theta_lift_so_type hK F E σ B a a' G X om om' h hq Φ' hΦ' hne
end GlobalTheory.ThKNonZero
