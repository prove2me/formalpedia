-- Prove2me | solution 1 for GlobalTheory.SUCong.levMap_mul_of_goodRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:13:57.668964+00:00
-- url     : https://prove2.me/submissions/965bdc1e-47c5-41c0-8e6e-ef8ac6237772

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_38.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapAdditive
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
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong
namespace GlobalTheory.SUCong
theorem _root_.solution {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ) :
    GoodRing S σ ϖ q → 1 ≤ k → ∀ (g h : GL n A), g ∈ congSU S σ H ϖ k → h ∈ congSU S σ H ϖ k →
    levMap S ϖ k ((g * h : GL n A) : Matrix n n A) =
      levMap S ϖ k (g : Matrix n n A) + levMap S ϖ k (h : Matrix n n A) := by
  intro hR hk g h hg hh
  obtain ⟨-, -, hϖS, -, hnz, -⟩ := hR
  have canc : ∀ m : ℕ, ∀ x : A, ϖ ^ m * x = 0 → x = 0 := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx; apply ih; apply hnz; rw [← mul_assoc, ← pow_succ']; exact hx
  have redAdd : ∀ a b, a ∈ S → b ∈ S → red S ϖ (a + b) = red S ϖ a + red S ϖ b := by
    intro a b ha hb
    simp only [red, dif_pos ha, dif_pos hb, dif_pos (add_mem ha hb)]
    rw [← map_add]; rfl
  have redPi : ∀ t ∈ S, red S ϖ (ϖ * t) = 0 := by
    intro t ht
    rw [red, dif_pos (mul_mem hϖS ht), Ideal.Quotient.eq_zero_iff_mem]
    have e : (⟨ϖ * t, mul_mem hϖS ht⟩ : S) = ⟨ϖ, hϖS⟩ * ⟨t, ht⟩ := rfl
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hgh := (congSU S σ H ϖ k).mul_mem hg hh
  let X : n → n → A := fun i j => Classical.choose (hg.2.2.2.2 i j)
  let Y : n → n → A := fun i j => Classical.choose (hh.2.2.2.2 i j)
  let Z : n → n → A := fun i j => Classical.choose (hgh.2.2.2.2 i j)
  have hX : ∀ i j, X i j ∈ S ∧ ((g : Matrix n n A) - 1) i j = ϖ ^ k * X i j :=
    fun i j => Classical.choose_spec (hg.2.2.2.2 i j)
  have hY : ∀ i j, Y i j ∈ S ∧ ((h : Matrix n n A) - 1) i j = ϖ ^ k * Y i j :=
    fun i j => Classical.choose_spec (hh.2.2.2.2 i j)
  have hZ : ∀ i j, Z i j ∈ S ∧ (((g * h : GL n A) : Matrix n n A) - 1) i j = ϖ ^ k * Z i j :=
    fun i j => Classical.choose_spec (hgh.2.2.2.2 i j)
  have hX2 : ∀ i j, ((g : Matrix n n A) - 1) i j = ϖ ^ k * X i j := fun i j => (hX i j).2
  have hY2 : ∀ i j, ((h : Matrix n n A) - 1) i j = ϖ ^ k * Y i j := fun i j => (hY i j).2
  have hZ2 : ∀ i j, (((g * h : GL n A) : Matrix n n A) - 1) i j = ϖ ^ k * Z i j :=
    fun i j => (hZ i j).2
  have e : ((g * h : GL n A) : Matrix n n A) - 1 = ((g : Matrix n n A) - 1) + ((h : Matrix n n A) - 1)
      + ((g : Matrix n n A) - 1) * ((h : Matrix n n A) - 1) := by
    rw [Units.val_mul]; noncomm_ring
  have key : ∀ i j, Z i j = X i j + Y i j + ϖ ^ k * ∑ l, X i l * Y l j := by
    intro i j
    have e1 := congrArg (fun M : Matrix n n A => M i j) e
    simp only [Matrix.add_apply, Matrix.mul_apply, hX2, hY2, hZ2] at e1
    have e2 : ∑ l, ϖ ^ k * X i l * (ϖ ^ k * Y l j) = ϖ ^ k * (ϖ ^ k * ∑ l, X i l * Y l j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    apply eq_of_sub_eq_zero
    apply canc k
    linear_combination e1 + e2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  ext i j
  simp only [levMap, Matrix.add_apply]
  rw [dif_pos (hgh.2.2.2.2 i j), dif_pos (hg.2.2.2.2 i j), dif_pos (hh.2.2.2.2 i j)]
  change red S ϖ (Z i j) = red S ϖ (X i j) + red S ϖ (Y i j)
  have hT : (∑ l, X i l * Y l j) ∈ S := Subring.sum_mem _ fun l _ => mul_mem (hX i l).1 (hY l j).1
  have hPm : ϖ ^ m * ∑ l, X i l * Y l j ∈ S := mul_mem (pow_mem hϖS m) hT
  have e3 : ϖ ^ (m + 1) * ∑ l, X i l * Y l j = ϖ * (ϖ ^ m * ∑ l, X i l * Y l j) := by ring
  rw [key, redAdd _ _ (add_mem (hX i j).1 (hY i j).1) (by rw [e3]; exact mul_mem hϖS hPm),
    redAdd _ _ (hX i j).1 (hY i j).1, e3, redPi _ hPm, add_zero]
end GlobalTheory.SUCong
