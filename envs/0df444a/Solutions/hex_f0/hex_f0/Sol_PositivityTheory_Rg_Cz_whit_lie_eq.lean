-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.whit_lie_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:15:23.029778+00:00
-- url     : https://prove2.me/submissions/89866738-a94b-45c1-a89a-b8d2b21b25c4

import Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
import Definitions.hex_b8.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ExistsUpperUnitary
import Definitions.hex_a8.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_HasDerivAtOfMulHom
import Definitions.hex_a8.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_HasDerivAtOfIntRel
import Definitions.hex_1b.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ConjSingleApply
import Definitions.hex_c8.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousAtEmb
import Definitions.hex_ff.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardAdelicAddChar
import Definitions.hex_f7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageOfIsCuspForm
import Definitions.hex_21.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_HasDerivAtDpsi
import Theorems.hex_ad.hex_93.Thm_PositivityTheory_Rg_Cz_hasDerivAt_dpsi
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_12.hex_75.Thm_GlobalTheory_CuspRep_Generic_whit_good
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_32.hex_08.Thm_GlobalTheory_T_isMirabolicWhittakerStage_of_isCuspForm
import Theorems.hex_48.hex_b1.Thm_PositivityTheory_Rg_Cz_hasDerivAt_of_intRel
import Theorems.hex_9a.hex_cc.Thm_PositivityTheory_Rg_Cz_intRel_sm
import Theorems.hex_ce.hex_20.Thm_PositivityTheory_Rg_Cz_intRel_whit
import Theorems.hex_fd.hex_9b.Thm_PositivityTheory_Rg_Cz_law_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.Cz
theorem _root_.solution {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) (π : CuspSub E a) (b : GL (Fin a) (Cinf E))
    (M : Matrix (Fin a) (Fin a) (Cinf E)) (hM : M * M = 0)
    (hMu : ∀ i j : Fin a, j ≤ i → (b.val * M * (b⁻¹).val) i j = 0) (φ : π.V) :
    whit ψ (a - 1) (lieOp π (toL M) φ).1.1 (infGL E a b) =
      dpsi ψ (sd (b.val * M * (b⁻¹).val)) * whit ψ (a - 1) φ.1.1 (infGL E a b) := by
  have hg : ∀ φ : π.V, Good ψ (a - 1) φ.1.1 := fun φ => GlobalTheory.T.isMirabolicWhittakerStage_of_isCuspForm E a ψ φ.1 (π.cusp _ φ.2)
  have h0 : a - 1 < a ∨ a - 1 = 0 := by omega
  have hrel : IntRel M hM φ.1.1 (lieOp π (toL M) φ).1.1 := intRel_sm M hM φ.1
  have hD := hasDerivAt_of_intRel M hM (whit_good hψ (a - 1) h0 (hg (lieOp π (toL M) φ))).1.cont
    (intRel_whit hψ M hM (a - 1) h0 (hg φ) (hg _) hrel) (infGL E a b)
  have he : (fun t => whit ψ (a - 1) φ.1.1 (infGL E a b * infGL E a (cu M hM t))) =
      fun t : ℝ => ψ (sInf E (t • sd (b.val * M * (b⁻¹).val))) * whit ψ (a - 1) φ.1.1 (infGL E a b) :=
    funext fun t => law_conj ψ _ (whit_good hψ (a - 1) h0 (hg φ)).1.law b M hM hMu t
  rw [he] at hD
  exact hD.unique ((hasDerivAt_dpsi hψ _).mul_const _)
end PositivityTheory.Rg.Cz
