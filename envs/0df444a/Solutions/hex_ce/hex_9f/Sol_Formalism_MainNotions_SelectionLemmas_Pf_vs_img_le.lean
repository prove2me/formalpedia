-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.vs_img_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:46.351505+00:00
-- url     : https://prove2.me/submissions/2d13735b-ffc6-44dd-a776-5a05bba6553e

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_55.hex_53.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_even
import Theorems.hex_26.hex_72.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vsDeg_eq
import Theorems.hex_75.hex_38.Thm_Formalism_MainNotions_SelectionLemmas_Pf_ordDeg_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
section Supp
variable {σ τ R : Type*} [CommRing R]
end Supp
section Wt
variable {n' r K : ℕ}
end Wt
section Fr
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
end Fr
section Seg
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K]
private theorem even_of_isW {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) {j x : ℤ}
    (hx : x ∈ F.letters j) (hw : F.IsW j x) : Even x := by
  unfold Frames.letters at hx
  unfold Frames.IsW at hw
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx
  obtain ⟨⟨hx0, -⟩, hT⟩ := hx
  have key : ∀ i, i < r → x ≤ F.fr (j - 1) i → ∃ i', i' < r ∧ x = F.fr (j - 1) i' := by
    intro i
    induction i with
    | zero => intro hi h; exact ⟨0, hi, le_antisymm h hx0⟩
    | succ k ih =>
      intro hi h
      by_cases hk : x ≤ F.fr (j - 1) k
      · exact ih (by omega) hk
      · by_cases he : x = F.fr (j - 1) (k + 1)
        · exact ⟨k + 1, hi, he⟩
        · exact absurd hT (hV.2.2.2.2.2.1 (j - 1) k x hi (by omega) (by omega))
  obtain ⟨i', hi', rfl⟩ := key (r - 1) (by have := NeZero.pos r; omega) hw
  exact (hV.2.2.2.2.1 (j - 1) i' hi').2
end Seg
section Num
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
variable {X p K}
end Num
section Main
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}
end Main
end Formalism.MainNotions.SelectionLemmas.Pf
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K]
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (he : Even n') {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (p : ℕ) (j : ℤ)
    (m : ℤ × Fin (r + K) →₀ ℕ) (hm : ∀ v ∈ m.support, v ∈ okVars F K j) :
    vsDeg (imgMon (fun v : ℤ × Fin (r + K) => (posOf n' v.1, v.2)) (fun v => p ^ F.dist j v.1) m) ≤
      ∑ x ∈ nonW F j, p ^ F.dist j x * ordDeg m x := by
  classical
  rw [vsDeg_eq, imgMon, Finsupp.sum, map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul]
  calc ∑ v ∈ m.support, p ^ F.dist j v.1 * m v * wtVS (posOf n' v.1, v.2)
      ≤ ∑ v ∈ nonW F j ×ˢ (Finset.univ : Finset (Fin (r + K))), p ^ F.dist j v.1 * m v * wtVS (posOf n' v.1, v.2) := by
        apply Finset.sum_le_sum_of_ne_zero
        intro v hv hne
        have hok := hm v hv
        simp only [okVars, Set.mem_setOf_eq] at hok
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        simp only [nonW, Finset.mem_filter]
        refine ⟨hok.1, fun hw => hne ?_⟩
        have hev : Even v.1 := even_of_isW hV hok.1 hw
        have hlt : ¬ r ≤ (v.2 : ℕ) := fun h => hok.2 h hw
        have hpe : Even (posOf n' v.1).val := (posOf_even he v.1).mpr hev
        simp [wtVS, hpe, hlt]
    _ = ∑ x ∈ nonW F j, p ^ F.dist j x * ordDeg m x := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ordDeg_eq he, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
end Formalism.MainNotions.SelectionLemmas.Pf
