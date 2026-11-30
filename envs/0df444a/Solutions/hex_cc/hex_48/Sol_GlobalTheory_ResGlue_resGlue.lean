-- Prove2me | solution 1 for GlobalTheory.ResGlue.resGlue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:23:19.026061+00:00
-- url     : https://prove2.me/submissions/9fccb0a1-3b25-4488-b3a0-3afeaac7922c

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
import Theorems.hex_09.hex_6a.Thm_P2M_GlobalTheory_ResGlue_red_sub__0516f57266d6
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_ResGlue_red_surj
import Theorems.hex_64.hex_03.Thm_GlobalTheory_ResGlue_red_pi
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
noncomputable section
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.ResGlue
variable {A : Type} [CommRing A]
namespace GlobalTheory.ResGlue
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ) (τ : Res S ϖ →+* Res S ϖ),
    GoodRing S σ ϖ q → GoodForm S σ H → (∀ a ∈ S, τ (red S ϖ a) = red S ϖ (σ a)) →
    ∃ k : Subring (Res S ϖ), ∃ w : Res S ϖ, ∃ H' : Matrix n n (Res S ϖ), (∀ x ∈ k, τ x = x) ∧
      w + τ w = 1 ∧ IsUnit (w - τ w) ∧ (∀ x : Res S ϖ, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) ∧
      (∀ x ∈ k, x ≠ 0 → ∃ y ∈ k, x * y = 1) ∧ Nat.card k = q ∧
      Formalism.UG.cT τ (H.map (red S ϖ)) = H.map (red S ϖ) ∧ H.map (red S ϖ) * H' = 1 := by
  intro A _ n _ _ S σ H ϖ q τ hG hF hτ
  obtain ⟨hinv, hS, hϖS, hσϖ, hnzd, ⟨w₀, hw₀S, hw1, ⟨u, huS, hu⟩, hdec⟩, hloc, hcard⟩ := hG
  obtain ⟨hH, hherm, H₁, hH₁, hHH₁⟩ := hF
  refine ⟨fixRes S σ ϖ, red S ϖ w₀, H₁.map (red S ϖ), ?_, ?_, ?_, ?_, ?_, hcard, ?_, ?_⟩
  · rintro _ ⟨a, ha, hσa, rfl⟩
    rw [hτ a ha, hσa]
  · rw [hτ w₀ hw₀S, ← red_add' hw₀S (hS w₀ hw₀S), hw1, red_one']
  · refine isUnit_iff_exists_inv.mpr ⟨red S ϖ u, ?_⟩
    rw [hτ w₀ hw₀S, ← red_sub' hw₀S (hS w₀ hw₀S), ← red_mul' (sub_mem hw₀S (hS w₀ hw₀S)) huS,
      hu, red_one']
  · intro x
    obtain ⟨s, hs, rfl⟩ := red_surj S ϖ x
    obtain ⟨a, ha, b, hb, hσa, hσb, rfl⟩ := hdec s hs
    refine ⟨red S ϖ a, ⟨a, ha, hσa, rfl⟩, red S ϖ b, ⟨b, hb, hσb, rfl⟩, ?_⟩
    rw [red_add' ha (mul_mem hb hw₀S), red_mul' hb hw₀S]
  · rintro _ ⟨a, ha, hσa, rfl⟩ hne
    have hnp : ¬ InPow S ϖ 1 a := by
      rintro ⟨s, hs, rfl⟩
      exact hne (by rw [pow_one]; exact red_pi hϖS hs)
    obtain ⟨b, hb, hab⟩ := hloc a ha hσa hnp
    have hσb : σ b = b := by
      have h1 : a * σ b = 1 := by rw [← hσa, ← map_mul, hab, map_one]
      calc σ b = σ b * (a * b) := by rw [hab, mul_one]
        _ = (a * σ b) * b := by ring
        _ = b := by rw [h1, one_mul]
    exact ⟨red S ϖ b, ⟨b, hb, hσb, rfl⟩, by rw [← red_mul' ha hb, hab, red_one']⟩
  · ext i j
    have e := congrFun (congrFun hherm i) j
    simp only [Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply] at e ⊢
    rw [hτ _ (hH j i), e]
  · let HS : Matrix n n S := fun i j => ⟨H i j, hH i j⟩
    let HS₁ : Matrix n n S := fun i j => ⟨H₁ i j, hH₁ i j⟩
    have hone : HS * HS₁ = 1 := by
      have e : (HS * HS₁).map S.subtype = (1 : Matrix n n S).map S.subtype := by
        rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
        exact hHH₁
      ext i j
      exact congrFun (congrFun e i) j
    have e1 : H.map (red S ϖ) = HS.map (Ideal.Quotient.mk (piIdeal S ϖ)) := by
      ext i j; exact red_mem (hH i j)
    have e2 : H₁.map (red S ϖ) = HS₁.map (Ideal.Quotient.mk (piIdeal S ϖ)) := by
      ext i j; exact red_mem (hH₁ i j)
    rw [e1, e2, ← Matrix.map_mul, hone, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.ResGlue
