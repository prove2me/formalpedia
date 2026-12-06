-- Prove2me | solution 1 for GlobalTheory.AinfEPow.ker_localizedTheta_eq_span_eisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:49:53.051378+00:00
-- url     : https://prove2.me/submissions/5dba774c-b623-42b5-a4c4-4e45843cf642

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_13.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvd
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfProperties
import Theorems.hex_6a.hex_c5.Thm_GlobalTheory_AinfEPow_theta_eq_zero_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_31.Thm_GlobalTheory_MemLoc_ker_localizedTheta_eq_span_of_dvd
import Theorems.hex_a1.hex_78.Thm_Reformulated_AutPerF_Ainf_theta_eq_zero_iff
import Theorems.hex_b1.hex_03.Thm_Reformulated_AutPerF_BdRPlus_theta_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.AinfEPow
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
namespace GlobalTheory.AinfEPow
theorem _root_.solution (bk : BK K) : Per.kerP l = Ideal.span {(algebraMap (Per.Ainf l) (Per.AinfP l)) (bk.ev bk.E)} :=
  GlobalTheory.MemLoc.ker_localizedTheta_eq_span_of_dvd l _ (fun a => theta_eq_zero_iff bk a)
end GlobalTheory.AinfEPow
