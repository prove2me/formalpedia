-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellD_const_1924400856c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:11.068643+00:00
-- url     : https://prove2.me/submissions/55b6f85e-dcd0-4a83-b978-b816f4c9055c

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_2d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246
import Theorems.hex_ba.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_faceSign_pair_da9c94b613b8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {n : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (z : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0 → Ω) (a : Ω)
    (hz : ∀ c : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0, CellMeets y c.1 → z c = a) : cellD S y 0 z = 0 := by
  funext I
  by_cases hI : CellMeets y I.1
  · rw [cellD_apply_of z I hI, Pi.zero_apply]
    have hsum : ∑ k, ((I.1 k).card - 1) = 1 := I.2.2
    have hpos : ∀ k, 1 ≤ (I.1 k).card := fun k => (I.2.1 k).card_pos
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, (I.1 k₁).card - 1 ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero (fun k _ => h k)] at hsum
      omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => (I.1 k).card - 1) (Finset.mem_univ k₁)
    rw [hsum] at hsplit
    have h2 : (I.1 k₁).card = 2 := by have := hpos k₁; omega
    have hrest : ∑ l ∈ Finset.univ.erase k₁, ((I.1 l).card - 1) = 0 := by omega
    have h1 : ∀ l, l ≠ k₁ → (I.1 l).card = 1 := fun l hl => by
      have := (Finset.sum_eq_zero_iff.mp hrest) l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
      have := hpos l
      omega
    rw [Finset.sum_eq_single k₁]
    · refine (Finset.sum_congr rfl (g := fun i => ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.faceSign I.1 k₁ i • a) fun i hi => ?_).trans
        (by rw [← Finset.sum_smul, sum_faceSign_pair I.1 k₁ h2 h1, zero_smul])
      split_ifs with h
      · rw [hz ⟨_, h⟩ (cellMeets_of_subset (update_erase_subset I.1 k₁ i) hI)]
      · exfalso
        apply h
        have hc : ((I.1 k₁).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, h2]
        refine ⟨fun l => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
        · rcases eq_or_ne l k₁ with rfl | hl
          · rw [Function.update_self]; exact Finset.card_pos.mp (by omega)
          · rw [Function.update_of_ne hl]; exact I.2.1 l
        · rcases eq_or_ne l k₁ with rfl | hl
          · rw [Function.update_self, hc, Nat.sub_self]
          · rw [Function.update_of_ne hl, h1 l hl, Nat.sub_self]
    · intro k _ hk
      refine Finset.sum_eq_zero fun i hi => ?_
      split_ifs with h
      · exfalso
        have hne := h.1 k
        rw [Function.update_self] at hne
        have hc : ((I.1 k).erase i).card = 0 := by rw [Finset.card_erase_of_mem hi, h1 k hk]
        rw [Finset.card_eq_zero] at hc
        rw [hc] at hne
        exact Finset.not_nonempty_empty hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ k₁) h
  · rw [cellD_apply_of_not z I hI]
    rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
