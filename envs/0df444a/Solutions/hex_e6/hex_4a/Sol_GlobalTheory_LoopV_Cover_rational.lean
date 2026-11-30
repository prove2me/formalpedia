-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:33:58.96091+00:00
-- url     : https://prove2.me/submissions/c7c4ce41-5001-455d-ac9e-2cdabfc06b71

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {A : Type} [Ring A] [Algebra ℝ A] (M : ℕ → Submodule ℝ A) (hanti : Antitone M)
  (hmul : ∀ i j x y, x ∈ M i → y ∈ M j → x * y ∈ M (i + j + 1))
include hanti hmul
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution (n : ℕ) (hn : M n = ⊥)
    (hgen : ∀ k, M (k + 1) ≤ Submodule.span ℝ {z | ∃ x ∈ M 0, ∃ y ∈ M k, z = x * y - y * x})
    (e : A → A) (he0 : e 0 = 1)
    (he : ∀ j x y, x ∈ M 0 → y ∈ M 0 → x - y ∈ M j → e x - e y - (x - y) ∈ M (j + 1))
    (Λ : Submodule ℤ A) (hΛ : ∀ x ∈ Λ, x ∈ M 0) (hsp : M 0 ≤ Submodule.span ℝ (Λ : Set A))
    (hgr : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z ∈ Λ, e x * e y = e z) (k : ℕ) :
    M k ≤ Submodule.span ℝ {x | x ∈ Λ ∧ x ∈ M k} := by
  set S : ℕ → Submodule ℝ A := fun k => Submodule.span ℝ {x | x ∈ Λ ∧ x ∈ M k} with hS
  have he1 : ∀ j x, x ∈ M j → e x - 1 - x ∈ M (j + 1) := fun j x hx => by
    simpa [he0] using he j x 0 (hanti (Nat.zero_le _) hx) (M 0).zero_mem (by simpa using hx)
  have hinj : ∀ j x y, x ∈ M 0 → y ∈ M 0 → e x - e y ∈ M j → x - y ∈ M j := by
    intro j x y hx hy
    induction j with
    | zero => exact fun _ => (M 0).sub_mem hx hy
    | succ j ih =>
      intro h
      have := (M _).sub_mem h (he j x y hx hy (ih (hanti (by omega) h)))
      simpa using this
  have hbr : ∀ k x y, x ∈ Λ → y ∈ Λ → y ∈ M k → x * y - y * x ∈ S (k + 1) ⊔ M (k + 2) := by
    intro k x y hx hy hyk
    obtain ⟨z₁, hz₁, e₁⟩ := hgr x hx y hy
    obtain ⟨z₂, hz₂, e₂⟩ := hgr y hy x hx
    have hx0 := hΛ x hx
    have hX := he1 0 x hx0
    have hY := he1 k y hyk
    set X := e x - 1 - x
    set Y := e y - 1 - y
    have hd : e z₁ - e z₂ - (x * y - y * x) ∈ M (k + 2) := by
      have : e z₁ - e z₂ - (x * y - y * x) =
          (X * y - y * X) + (x * Y - Y * x) + (X * Y - Y * X) := by
        rw [← e₁, ← e₂]; simp only [X, Y]; noncomm_ring
      rw [this]
      refine (M _).add_mem ((M _).add_mem ((M _).sub_mem ?_ ?_) ((M _).sub_mem ?_ ?_))
        ((M _).sub_mem ?_ ?_)
      · exact hanti (by omega) (hmul _ _ _ _ hX hyk)
      · exact hanti (by omega) (hmul _ _ _ _ hyk hX)
      · exact hanti (by omega) (hmul _ _ _ _ hx0 hY)
      · exact hanti (by omega) (hmul _ _ _ _ hY hx0)
      · exact hanti (by omega) (hmul _ _ _ _ hX hY)
      · exact hanti (by omega) (hmul _ _ _ _ hY hX)
    have hc : x * y - y * x ∈ M (k + 1) :=
      (M _).sub_mem (hanti (by omega) (hmul _ _ _ _ hx0 hyk)) (hanti (by omega) (hmul _ _ _ _ hyk hx0))
    have hz : z₁ - z₂ ∈ M (k + 1) := hinj _ _ _ (hΛ _ hz₁) (hΛ _ hz₂)
      (by simpa using (M _).add_mem (hanti (by omega : k + 1 ≤ k + 2) hd) hc)
    have h2 := he _ _ _ (hΛ _ hz₁) (hΛ _ hz₂) hz
    have : x * y - y * x = (z₁ - z₂) +
        ((e z₁ - e z₂ - (z₁ - z₂)) - (e z₁ - e z₂ - (x * y - y * x))) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨Λ.sub_mem hz₁ hz₂, hz⟩) ((M _).sub_mem h2 hd)
  have c1 : ∀ k, M k ≤ S k ⊔ M (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine hsp.trans (le_sup_of_le_left (Submodule.span_mono fun x hx => ⟨hx, hΛ x hx⟩))
    | succ k ih =>
      refine (hgen k).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨s, hs, m, hm, rfl⟩ := Submodule.mem_sup.1 (ih hy)
      have : x * (s + m) - (s + m) * x = (x * s - s * x) + (x * m - m * x) := by noncomm_ring
      rw [this]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right ((M _).sub_mem
        (hanti (by omega) (hmul _ _ _ _ hx hm)) (hanti (by omega) (hmul _ _ _ _ hm hx))))
      have hx' := hsp hx
      clear hx hy this
      induction hx' using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb =>
        convert Submodule.add_mem _ ha hb using 1; noncomm_ring
      | smul r a _ ha =>
        convert Submodule.smul_mem _ r ha using 1; simp [smul_sub]
      | mem a ha =>
        induction hs using Submodule.span_induction with
        | zero => simp
        | add b c _ _ hb hc =>
          convert Submodule.add_mem _ hb hc using 1; noncomm_ring
        | smul r b _ hb =>
          convert Submodule.smul_mem _ r hb using 1; simp [smul_sub]
        | mem b hb => exact hbr k a b ha hb.1 hb.2
  have c2 : ∀ j k, n ≤ k + j → M k ≤ S k := by
    intro j
    induction j with
    | zero => intro k hk; exact (hanti hk).trans (by simp [hn])
    | succ j ih =>
      intro k hk
      refine (c1 k).trans (sup_le le_rfl ((ih (k + 1) (by omega)).trans ?_))
      exact Submodule.span_mono fun x hx => ⟨hx.1, hanti (by omega) hx.2⟩
  exact c2 n k (by omega)
end GlobalTheory.LoopV.Cover
