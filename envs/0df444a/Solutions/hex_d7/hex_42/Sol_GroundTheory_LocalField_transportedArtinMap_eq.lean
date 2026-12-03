-- Prove2me | solution 1 for GroundTheory.LocalField.transportedArtinMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:19.400744+00:00
-- url     : https://prove2.me/submissions/bb0848f5-08ae-430c-87a1-11cd49fecda8

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Theorems.hex_03.hex_ba.Thm_GroundTheory_LocalField_finiteDimensional_transportField
import Theorems.hex_51.hex_c4.Thm_GroundTheory_LocalField_norm_transportField
import Theorems.hex_c9.hex_67.Thm_GroundTheory_LocalField_symm_vle_iff
import Theorems.hex_5d.hex_15.Thm_GroundTheory_LocalField_coe_integerEquivOfVle
import Theorems.hex_7f.hex_ca.Thm_GroundTheory_LocalField_card_residueField_eq_of_vle
import Theorems.hex_9d.hex_68.Thm_GroundTheory_LocalField_natCast_residueField_ne_zero_iff
import Theorems.hex_6b.hex_32.Thm_GroundTheory_LocalField_ord_apply_of_vle
import Theorems.hex_1a.hex_9d.Thm_GroundTheory_LocalField_apply_mem_maximalUnramifiedExtension_of_vle
import Theorems.hex_50.hex_95.Thm_P2M_GroundTheory_LocalField_transportedArtinMap_apply__4016bd101504
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_fe.hex_7b.Thm_GroundTheory_LocalField_eq_localArtinMap_of
import Theorems.hex_12.hex_8d.Thm_GroundTheory_LocalField_eq_maximalUnramifiedExtensionFrobenius_iff
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_45.hex_e0.Thm_GroundTheory_LocalField_ker_restrictAb_localArtinMap
import Theorems.hex_13.hex_00.Thm_GroundTheory_LocalField_localArtinMap_uniformizer_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_c4.hex_70.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionFrobenius_apply_of_pow_eq_one
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_f0.hex_7a.Thm_GroundTheory_LocalField_mem_unramifiedRoots_iff
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_1d.hex_04.Thm_GroundTheory_LocalField_restrictAb_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


attribute [local simp] GroundTheory.LocalField.coe_integerEquivOfVle

set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
  (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
include he
namespace GroundTheory.LocalField
theorem _root_.solution : transportedArtinMap K Ω e ε hε = localArtinMap K' Ω' := by
  have he' := symm_vle_iff e he
  have hε' := symm_algebraMap_transport e ε hε
  refine eq_localArtinMap_of (fun π' hπ' => ?_) (fun L' _ _ x' hx' => ?_)
  ·
    set π : Kˣ := Units.map e.symm.toRingHom.toMonoidHom π'
    have hπ : ord (π : K) = 1 := by
      rw [← hπ', ← ord_apply_of_vle e.symm he' π']
      rfl
    rw [eq_maximalUnramifiedExtensionFrobenius_iff]
    intro ξ hξ
    obtain ⟨m, hm, hξm⟩ := mem_unramifiedRoots_iff.1 hξ
    apply Subtype.ext
    rw [restrictAb_apply, transportedArtinMap_apply']
    have hur : ε.symm (ξ : Ω') ∈ maximalUnramifiedExtension K Ω := by
      have := apply_mem_maximalUnramifiedExtension_of_vle e.symm he' ε.symm hε' ξ.2
      exact this
    have h1 := localArtinMap_uniformizer_apply (Ω := Ω) hπ hur
    have hm' : (m : 𝓀[K]) ≠ 0 := (natCast_residueField_ne_zero_iff e he m).1 hm
    have hpow : (⟨ε.symm (ξ : Ω'), hur⟩ : maximalUnramifiedExtension K Ω) ^ m = 1 := by
      apply Subtype.ext
      have := congrArg Subtype.val hξm
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this ⊢
      rw [← map_pow, this, map_one]
    rw [maximalUnramifiedExtensionFrobenius_apply_of_pow_eq_one hm' hpow] at h1
    rw [show (⟨ε.symm (ξ : Ω'), _⟩ : maximalAbelianExtension K Ω) =
      ⟨ε.symm (ξ : Ω'), maximalUnramifiedExtension_le_maximalAbelianExtension hur⟩ from rfl, h1]
    simp only [SubmonoidClass.coe_pow, map_pow, RingEquiv.apply_symm_apply,
      card_residueField_eq_of_vle e he]
  ·
    set L := transportField e.symm ε.symm hε' L'
    have : FiniteDimensional K L := finiteDimensional_transportField e.symm ε.symm hε' L'
    have : IsAbelianGalois K L := isAbelianGalois_transportField e.symm ε.symm hε' L'
    obtain ⟨z', rfl⟩ := hx'
    set x : Kˣ := Units.map e.symm.toRingHom.toMonoidHom (normUnits K' L' z')
    have hx : x ∈ (normUnits K L).range := by
      refine ⟨Units.map (transportFieldEquiv e.symm ε.symm hε' L').toRingHom.toMonoidHom z', ?_⟩
      apply Units.ext
      change Algebra.norm K (transportFieldEquiv e.symm ε.symm hε' L' (z' : L')) =
        e.symm (Algebra.norm K' (z' : L'))
      exact (norm_transportField e.symm ε.symm hε' L' (z' : L')).symm
    have hker : restrictAb L (le_maximalAbelianExtension L) (localArtinMap K Ω x) = 1 := by
      rw [← MonoidHom.comp_apply, ← MonoidHom.mem_ker, ker_restrictAb_localArtinMap]
      exact hx
    ext y'
    rw [restrictAb_apply, transportedArtinMap_apply', AlgEquiv.one_apply]
    have hyL : ε.symm (y' : Ω') ∈ L := by
      rw [mem_transportField, RingEquiv.symm_symm, RingEquiv.apply_symm_apply]
      exact y'.2
    have h2 := congrArg (fun ρ : L ≃ₐ[K] L => ((ρ ⟨ε.symm (y' : Ω'), hyL⟩ : L) : Ω)) hker
    simp only [restrictAb_apply, AlgEquiv.one_apply] at h2
    rw [h2, RingEquiv.apply_symm_apply]
end GroundTheory.LocalField
