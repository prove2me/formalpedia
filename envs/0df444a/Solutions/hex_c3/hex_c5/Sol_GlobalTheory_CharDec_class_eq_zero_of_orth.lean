-- Prove2me | solution 1 for GlobalTheory.CharDec.class_eq_zero_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:48:06.931139+00:00
-- url     : https://prove2.me/submissions/b2693205-3f49-4c1e-ab85-b2dc241630d7

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d3.hex_4f.Thm_GlobalTheory_T_finite_irrCharacters_and_finsum_centralIdempotents_eq_one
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
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CharDec
namespace GlobalTheory.CharDec
theorem _root_.solution {G : Type} [Group G] [Fintype G] (f : G → ℂ) (hf : IsClass f)
    (h0 : ∀ ρ : G → ℂ, IsIrr ρ → ip f ρ = 0) : f = 0 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA : ∀ ρ, IsIrr ρ → ∀ y, ∑ x, f x * ρ (x⁻¹ * y) = 0 := by
    intro ρ hρ y
    have hρ' := hρ
    obtain ⟨V, hS, hV⟩ := hρ
    let T : V →ₗ[ℂ] V := ∑ x, f x • V.ρ x⁻¹
    have hcomm : ∀ h : G, ∀ v : V, T (V.ρ h v) = V.ρ h (T v) := by
      intro h v
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      have e1 : ∀ x, V.ρ x⁻¹ (V.ρ h v) = V.ρ (x⁻¹ * h) v := fun x => by rw [map_mul, Module.End.mul_apply]
      have e2 : ∀ x, V.ρ h (V.ρ x⁻¹ v) = V.ρ (h * x⁻¹) v := fun x => by rw [map_mul, Module.End.mul_apply]
      simp only [e1, e2]
      rw [← (MulAut.conj h).toEquiv.sum_comp]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
      rw [hf w h]
      congr 3
      group
    haveI := hS
    let f' : V ⟶ V := ⟨FGModuleCat.ofHom T, fun g => by
      ext v
      exact hcomm g v⟩
    obtain ⟨c, hc⟩ := CategoryTheory.endomorphism_simple_eq_smul_id ℂ f'
    have hTc : ∀ v, T v = c • v := fun v => by
      have := congrArg (fun φ : V ⟶ V => φ.hom.hom v) hc
      exact this.symm
    have htr : LinearMap.trace ℂ V T = 0 := by
      have h1 := h0 ρ hρ'
      unfold ip at h1
      have h2 : ∑ x, f x * ρ x⁻¹ = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h (inv_ne_zero hG)
        · exact h
      simp only [T, map_sum, map_smul, smul_eq_mul]
      rw [← h2]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hV x⁻¹]
      rfl
    have hT0 : T = 0 := by
      have hT : T = c • LinearMap.id := LinearMap.ext hTc
      rw [hT, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
      rcases mul_eq_zero.1 htr with hc0 | hd
      · rw [hT, hc0, zero_smul]
      · haveI : Subsingleton V := Module.finrank_zero_iff.1 (by exact_mod_cast hd)
        exact Subsingleton.elim _ _
    have hy : LinearMap.trace ℂ V (T ∘ₗ V.ρ y) = ∑ x, f x * ρ (x⁻¹ * y) := by
      have hS' : T ∘ₗ V.ρ y = ∑ x, f x • (V.ρ x⁻¹ ∘ₗ V.ρ y) := LinearMap.ext fun v => by
        simp only [T, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hS']
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hV]
      congr 1
      show _ = LinearMap.trace ℂ V (V.ρ (x⁻¹ * y))
      rw [map_mul, Module.End.mul_eq_comp]
    rw [← hy, hT0, LinearMap.zero_comp, map_zero]
  obtain ⟨hS, hsum⟩ := GlobalTheory.T.finite_irrCharacters_and_finsum_centralIdempotents_eq_one G
  rw [finsum_mem_eq_finite_toFinset_sum _ hS] at hsum
  have hB : ∀ w : G, ∑ ρ ∈ hS.toFinset, ρ 1 / (Fintype.card G : ℂ) * ρ w⁻¹ = if w = 1 then 1 else 0 := by
    intro w
    have := congrArg (fun a : MonoidAlgebra ℂ G => a.coeff w) hsum
    simp only [MonoidAlgebra.coeff_sum, zOf, Finsupp.finset_sum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [eq_comm]
  funext z
  show f z = 0
  calc f z = ∑ x, f x * (if z⁻¹ * x = 1 then 1 else 0) := by
        simp [inv_mul_eq_one]
    _ = ∑ x, f x * ∑ ρ ∈ hS.toFinset, ρ 1 / (Fintype.card G : ℂ) * ρ (x⁻¹ * z) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hB]
        simp [mul_inv_rev]
    _ = ∑ ρ ∈ hS.toFinset, ρ 1 / (Fintype.card G : ℂ) * ∑ x, f x * ρ (x⁻¹ * z) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := Finset.sum_eq_zero fun ρ hρ => by
        rw [hA ρ (by simpa using hρ) z, mul_zero]
end GlobalTheory.CharDec
