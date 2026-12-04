-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrobRec.frobU_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:43.524854+00:00
-- url     : https://prove2.me/submissions/6bc6faa5-b3ad-4d0b-88b0-2574d436de9c

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_46.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplittingStatement
import Definitions.hex_25.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryFrobeniusReciprocity
import Theorems.hex_67.hex_b2.Thm_GlobalTheory_CompanionTheory_FrobRec_coeffMap_apply
import Theorems.hex_de.hex_c1.Thm_GlobalTheory_CompanionTheory_FrobRec_coeffMap_equivariant
import Theorems.hex_3d.hex_21.Thm_GlobalTheory_CompanionTheory_FrobRec_coeffMap_injective
import Theorems.hex_2d.hex_7a.Thm_GlobalTheory_CompanionTheory_FrobRec_coeffMap_mem
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_3b.hex_b8.Thm_GlobalTheory_LFun_HasParamOff_unique
import Theorems.hex_a4.hex_96.Thm_GlobalTheory_LFun_HasParam_exists_vec
import Theorems.hex_47.hex_97.Thm_GlobalTheory_LFun_HasParam_unique
import Theorems.hex_8a.hex_c4.Thm_GlobalTheory_LFun_HasSatGL_exists_vec
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_96.hex_81.Thm_GlobalTheory_LFun_HasSatU_exists_vec
import Theorems.hex_00.hex_22.Thm_GlobalTheory_LFun_HasSatU_unique
import Theorems.hex_66.hex_14.Thm_GlobalTheory_LFun_IsConjAt_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_LFun_IsParamVecOff_unique
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_LFun_IsParamVec_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_LFun_IsSatVecU_unique
import Theorems.hex_86.hex_c9.Thm_GlobalTheory_LFun_IsSysParamOff_unique
import Theorems.hex_fd.hex_88.Thm_GlobalTheory_LFun_IsSysParam_unique
import Theorems.hex_4d.hex_dd.Thm_GlobalTheory_LFun_isSatVecU_of_isSphericalU
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobRec
namespace GlobalTheory.CompanionTheory.FrobRec
theorem _root_.solution (hsplit : BorelSplitU) : FrobU := by
  intro L _ _ _ ϖ σ q n V _ _ ρ α hU _ hIrr hSat β lam hJ hlam hT
  have hmem := coeffMap_mem hsplit hU.1 hJ hT
  have hinj := coeffMap_injective hIrr hlam
  have heq := coeffMap_equivariant ρ lam
  refine ⟨?_, (coeffMap ρ lam).codRestrict (psSpaceU σ q β) hmem, ?_, fun g v => ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hSat.exists_vec
    have h0 : coeffMap ρ lam v₀ ≠ 0 := fun h => hv₀.1 (hinj (h.trans (map_zero _).symm))
    have hα : IsSatVecU ϖ q (rightReg ℂ _ ℂ) (coeffMap ρ lam v₀) α := hv₀.map hU _ heq h0
    have hsph : IsSphericalU q (fun i => (β i : ℂ)) (coeffMap ρ lam v₀) := by
      intro b g k hb hk
      have h1 : coeffMap ρ lam v₀ (b * g * k) = coeffMap ρ lam v₀ (b * g) := by
        rw [coeffMap_apply, coeffMap_apply, map_mul (ρ) (b * g) k, Module.End.mul_apply,
          GlobalTheory.LGrp.mem_fixed.1 hv₀.2.1 k hk]
      rw [h1]
      exact hmem v₀ b g hb
    exact hα.unique hU (isSatVecU_of_isSphericalU hU hsph h0)
  · intro a b hab
    exact hinj (congrArg Subtype.val hab)
  · exact Subtype.ext (heq g v)
end GlobalTheory.CompanionTheory.FrobRec
