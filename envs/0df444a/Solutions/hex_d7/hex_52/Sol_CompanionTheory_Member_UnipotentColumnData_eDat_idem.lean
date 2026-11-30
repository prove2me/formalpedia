-- Prove2me | solution 1 for CompanionTheory.Member.UnipotentColumnData.eDat_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:34:55.039129+00:00
-- url     : https://prove2.me/submissions/98298c2c-bf1d-49e4-88d5-cc94026e1fa3

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]
private theorem eDat_eq_inv_card_smul_sum_single {N : ℕ} (P : Mt g N → Prop) (φ : Mt g N → ZMod g)
    (ψ : AddChar (ZMod g) ℂ) :
    eDat g N P φ ψ = (((Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card : ℂ))⁻¹ •
      ∑ u ∈ Finset.univ.filter (fun u : Gn g N => P (u : Mt g N)),
        MonoidAlgebra.single u (ψ (φ (u : Mt g N)))⁻¹ := by
  unfold eDat
  rfl
end CompanionTheory.Member.UnipotentColumnData
end
section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
end
end

set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]
namespace CompanionTheory.Member.UnipotentColumnData
theorem _root_.solution {N : ℕ} (P : Mt g N → Prop) (φ : Mt g N → ZMod g) (ψ : AddChar (ZMod g) ℂ)
    (h1 : P 1) (hmul : ∀ M M', P M → P M' → P (M * M'))
    (hφ : ∀ M M', P M → P M' → φ (M * M') = φ M + φ M') :
    eDat g N P φ ψ * eDat g N P φ ψ = eDat g N P φ ψ ∧
      (eDat g N P φ ψ).coeff 1 =
        ((Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card : ℂ)⁻¹ := by
  rw [eDat_eq_inv_card_smul_sum_single]
  set J := Finset.univ.filter fun u : Gn g N => P (u : Mt g N) with hJ
  have hφ1 : φ 1 = 0 := by
    have e := hφ 1 1 h1 h1
    rw [mul_one] at e
    linear_combination -e
  have h1J : (1 : Gn g N) ∈ J := by
    rw [hJ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [Units.val_one]; exact h1⟩
  have hJne : (J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, h1J⟩)
  have hmulJ : ∀ u ∈ J, ∀ v ∈ J, u * v ∈ J := by
    intro u hu v hv
    rw [hJ, Finset.mem_filter] at hu hv ⊢
    exact ⟨Finset.mem_univ _, by rw [Units.val_mul]; exact hmul _ _ hu.2 hv.2⟩
  have hx : ∀ u ∈ J, ∀ v ∈ J, (ψ (φ ((u * v : Gn g N) : Mt g N)))⁻¹ =
      (ψ (φ (u : Mt g N)))⁻¹ * (ψ (φ (v : Mt g N)))⁻¹ := by
    intro u hu v hv
    rw [hJ, Finset.mem_filter] at hu hv
    rw [Units.val_mul, hφ _ _ hu.2 hv.2, AddChar.map_add_eq_mul, mul_inv]
  have hshift : ∀ u ∈ J, ∑ v ∈ J, MonoidAlgebra.single (u * v) (ψ (φ ((u * v : Gn g N) : Mt g N)))⁻¹ =
      ∑ w ∈ J, MonoidAlgebra.single w (ψ (φ (w : Mt g N)))⁻¹ := by
    intro u hu
    have himg : J.image (fun v => u * v) = J := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact hmulJ u hu v hv
      · rw [Finset.card_image_of_injective _ (mul_right_injective u)]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (mul_right_injective u).injOn]
  refine ⟨?_, ?_⟩
  · rw [smul_mul_smul_comm, Finset.sum_mul_sum]
    have hsq : ∑ u ∈ J, ∑ v ∈ J, MonoidAlgebra.single u (ψ (φ (u : Mt g N)))⁻¹ *
          MonoidAlgebra.single v (ψ (φ (v : Mt g N)))⁻¹ =
        ∑ _u ∈ J, ∑ w ∈ J, MonoidAlgebra.single w (ψ (φ (w : Mt g N)))⁻¹ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hshift u hu]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [MonoidAlgebra.single_mul_single, hx u hu v hv]
    rw [hsq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ hJne, mul_one]
  · rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul,
      Finset.sum_eq_single (1 : Gn g N)]
    · simp [hφ1]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd h1J h
end CompanionTheory.Member.UnipotentColumnData
