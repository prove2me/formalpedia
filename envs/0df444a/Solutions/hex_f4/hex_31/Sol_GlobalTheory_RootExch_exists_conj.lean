-- Prove2me | solution 1 for GlobalTheory.RootExch.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:11.166269+00:00
-- url     : https://prove2.me/submissions/48c0d650-e459-46c9-a560-1b119823bdee

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
import Theorems.hex_56.hex_06.Thm_GlobalTheory_RootExch_conj_pat
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_RootExch_patChar_val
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



set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.RootExch
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) {Φ Φ₁ E : Fin N → Fin N → Prop}
    (hE : ∀ a, ¬ E a a) {u v p q : Fin N} (hpq : E p q)
    (H : ∀ x y, (x = u ∨ Φ x u) → (v = y ∨ Φ v y) → Φ₁ x y ∧ (E x y → x = p ∧ y = q))
    (hunit : ∀ M : Mt g N, InPat Φ₁ M → IsUnit M) (huv : p ≠ u ∨ v ≠ q)
    (H₁ : Subgroup (Gn g N)) (hH₁ : ∀ x, x ∈ H₁ ↔ InPat Φ₁ (x : Mt g N)) (hm)
    (h : Gn g N) (hA : InPat Φ ((h⁻¹ : Gn g N) : Mt g N)) (hB : InPat Φ (h : Mt g N))
    (hne : ((h⁻¹ : Gn g N) : Mt g N) p u * (h : Mt g N) v q ≠ 0) :
    ∃ a a' : H₁, (a' : Gn g N) = h⁻¹ * a * h ∧ patChar ψ E hE H₁ hm a' ≠ patChar ψ E hE H₁ hm a := by
  obtain ⟨s₀, hs₀⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨t, ht⟩ : ∃ t : ZMod g, ((h⁻¹ : Gn g N) : Mt g N) p u * t * (h : Mt g N) v q = s₀ :=
    ⟨(((h⁻¹ : Gn g N) : Mt g N) p u * (h : Mt g N) v q)⁻¹ * s₀, by
      rw [show ∀ x y z w : ZMod g, x * (z * w) * y = x * y * z * w from fun x y z w => by ring,
        mul_inv_cancel₀ hne, one_mul]⟩
  have h1 : InPat Φ (1 : Mt g N) := fun a b _ => rfl
  obtain ⟨hM1, hM2⟩ := conj_pat hE hpq H h1 h1 t
  rw [one_mul, mul_one] at hM1 hM2
  have hzero : sumAt E (1 + Matrix.single u v t) = 0 := by
    rw [hM2]
    rcases huv with h' | h'
    · rw [Matrix.one_apply_ne h', zero_mul, zero_mul]
    · rw [Matrix.one_apply_ne h', mul_zero]
  obtain ⟨hA1, hA2⟩ := conj_pat hE hpq H hA hB t
  set a₀ : Gn g N := (hunit _ hM1).unit with ha₀def
  have ha₀ : (a₀ : Mt g N) = 1 + Matrix.single u v t := IsUnit.unit_spec _
  have hconj : ((h⁻¹ * a₀ * h : Gn g N) : Mt g N) =
      1 + ((h⁻¹ : Gn g N) : Mt g N) * Matrix.single u v t * (h : Mt g N) := by
    rw [Units.val_mul, Units.val_mul, ha₀, mul_add, add_mul, mul_one, Units.inv_mul]
  have hin : a₀ ∈ H₁ := (hH₁ _).2 (by rw [ha₀]; exact hM1)
  have hin' : h⁻¹ * a₀ * h ∈ H₁ := (hH₁ _).2 (by rw [hconj]; exact hA1)
  refine ⟨⟨a₀, hin⟩, ⟨h⁻¹ * a₀ * h, hin'⟩, rfl, fun heq => hs₀ ?_⟩
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) heq
  simp only [patChar_val] at hv
  change ψ (sumAt E ((h⁻¹ * a₀ * h : Gn g N) : Mt g N)) = ψ (sumAt E (a₀ : Mt g N)) at hv
  rw [hconj, hA2, ht, ha₀, hzero, AddChar.map_zero_eq_one] at hv
  exact hv
end GlobalTheory.RootExch
