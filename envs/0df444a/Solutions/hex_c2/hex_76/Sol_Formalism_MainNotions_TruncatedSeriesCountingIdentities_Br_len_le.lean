-- Prove2me | solution 1 for Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.len_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:07:52.01594+00:00
-- url     : https://prove2.me/submissions/4121976c-14b9-49b4-abed-18f73a84f420

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Theorems.hex_d6.hex_9d.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_quot_le
import Theorems.hex_5b.hex_9e.Thm_P2M_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_coe_sum__dc1dd2cea9e5
import Theorems.hex_54.hex_ac.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_exists_ind
import Theorems.hex_e7.hex_a0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_mul_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Module IsDiscreteValuationRing Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.TruncatedSeriesCountingIdentities
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
open Formalism.NG Formalism.NG.QuotientPowerLengths
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type} [Fintype X]
  {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M)
namespace Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
theorem _root_.solution (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y)
    (L : Submodule O (TensorProduct O (FractionRing O) M)) (S : Finset X) :
    Module.length O
      (↥((L ⊔ (VS T (actK T act).toRingHom (S : Set X)ᶜ).restrictScalars O) ⊓
          (VS T (actK T act).toRingHom (S : Set X)).restrictScalars O) ⧸
        (L ⊓ (VS T (actK T act).toRingHom (S : Set X)).restrictScalars O).comap
          ((L ⊔ (VS T (actK T act).toRingHom (S : Set X)ᶜ).restrictScalars O) ⊓
            (VS T (actK T act).toRingHom (S : Set X)).restrictScalars O).subtype) ≤
      Module.length O (CongMod T (actK T act).toRingHom L (S : Set X)) := by
  classical
  obtain ⟨C, hC, hind⟩ := exists_ind T hsep
  choose e he using fun x : X => hind {x}
  have hsumAll : ∑ x, e x = algebraMap O T C := by
    apply Subtype.ext
    funext y
    rw [coe_sum' T]
    simp [he]
  have hfun : ∀ (s : Finset X) y, ((∑ x ∈ s, e x : T) : X → O) y = if y ∈ s then C else 0 := by
    intro s y
    rw [coe_sum' T]
    simp [he]
  have hmemV : ∀ x (v : TensorProduct O (FractionRing O) M),
      actK T act (e x) v ∈ Vx T (actK T act).toRingHom x := by
    intro x v
    unfold Formalism.NG.Vx
    refine Submodule.mem_iInf _ |>.mpr fun f => ?_
    rw [LinearMap.mem_ker]
    have hm := mul_ind T (he x) f
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← Module.End.mul_apply, ← map_mul, hm, map_smul, LinearMap.smul_apply, algebraMap_smul,
      sub_self]
  have hvx : ∀ x (f : T) (v : TensorProduct O (FractionRing O) M),
      v ∈ Vx T (actK T act).toRingHom x →
        actK T act f v = algebraMap O (FractionRing O) ((f : X → O) x) • v := by
    intro x f v hv
    unfold Formalism.NG.Vx at hv
    have h := (Submodule.mem_iInf _).mp hv f
    rw [LinearMap.mem_ker] at h
    simpa [sub_eq_zero] using h
  have hcK : algebraMap O (FractionRing O) C ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr hC
  have hAle : VS T (actK T act).toRingHom (S : Set X) ≤
      LinearMap.ker (actK T act (∑ x ∈ S, e x) - algebraMap O (FractionRing O) C • LinearMap.id) := by
    unfold Formalism.NG.VS
    refine iSup₂_le fun x hx => ?_
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hvx x _ v hv, hfun S x,
      if_pos (Finset.mem_coe.mp hx)]
    simp
  have hBle : VS T (actK T act).toRingHom ((S : Set X)ᶜ) ≤
      LinearMap.ker (actK T act (∑ x ∈ S, e x)) := by
    unfold Formalism.NG.VS
    refine iSup₂_le fun x hx => ?_
    intro v hv
    have hx' : x ∉ S := fun h => hx (Finset.mem_coe.mpr h)
    rw [LinearMap.mem_ker, hvx x _ v hv, hfun S x, if_neg hx']
    simp
  have hPA' : ∀ v, actK T act (∑ x ∈ S, e x) v ∈ VS T (actK T act).toRingHom (S : Set X) := by
    intro v
    rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun x hx => ?_
    unfold Formalism.NG.VS
    exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem (Finset.mem_coe.mpr hx) (hmemV x v))
  have hrest : ∀ v, actK T act (∑ x ∈ Finset.univ \ S, e x) v ∈
      VS T (actK T act).toRingHom ((S : Set X)ᶜ) := by
    intro v
    rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hx' : x ∈ ((S : Set X)ᶜ) := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_coe.mp h)
    unfold Formalism.NG.VS
    exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx' (hmemV x v))
  have hcv : ∀ v, algebraMap O (FractionRing O) C • v =
      actK T act (∑ x ∈ Finset.univ \ S, e x) v + actK T act (∑ x ∈ S, e x) v := by
    intro v
    rw [← LinearMap.add_apply, ← map_add, Finset.sum_sdiff (Finset.subset_univ S), hsumAll,
      AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul]
  have hPB' : ∀ v, v - (algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ S, e x) v ∈
      VS T (actK T act).toRingHom ((S : Set X)ᶜ) := by
    intro v
    have h1 : v - (algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ S, e x) v =
        (algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ Finset.univ \ S, e x) v := by
      rw [eq_inv_smul_iff₀ hcK, smul_sub, hcv v, smul_smul, mul_inv_cancel₀ hcK, one_smul,
        add_sub_cancel_right]
    rw [h1]
    exact Submodule.smul_mem _ _ (hrest v)
  let P : TensorProduct O (FractionRing O) M →ₗ[O] TensorProduct O (FractionRing O) M :=
    ((algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ S, e x)).restrictScalars O
  refine quot_le L _ _ P ?_ ?_ ?_ ?_
  · intro v hv
    have h := hAle hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
    show (algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ S, e x) v = v
    rw [h, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, inv_mul_cancel₀ hcK, one_smul]
  · intro v hv
    have h := LinearMap.mem_ker.mp (hBle hv)
    show (algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ S, e x) v = 0
    rw [h, smul_zero]
  · intro v
    show (algebraMap O (FractionRing O) C)⁻¹ • actK T act (∑ x ∈ S, e x) v ∈
      VS T (actK T act).toRingHom (S : Set X)
    exact Submodule.smul_mem _ _ (hPA' v)
  · intro v
    exact hPB' v
end Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
