-- Prove2me | solution 1 for Nikodym.LowerBound.layerCard_lift_eq_cum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:03.136055+00:00
-- url     : https://prove2.me/submissions/c8915f2c-b988-4f20-b3e6-36f28ae730b9

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Theorems.hex_e2.hex_4c.Thm_Nikodym_LowerBound_mem_lift
import Theorems.hex_dc.hex_43.Thm_Nikodym_LowerBound_mem_layer


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ)) (t : ℕ) :
    layerCard (lift S) t = cum S t := by
  classical
  have hmaps : ∀ β ∈ layer (lift S) t, (∑ i, Fin.init β i) ∈ range (t + 1) := by
    intro β hβ
    rw [mem_range, Nat.lt_succ_iff, ← (mem_layer.mp hβ).1, Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  rw [layerCard, cum, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hs)
  rw [layerCard]
  refine card_bij' (fun β _ ↦ Fin.init β) (fun α _ ↦ Fin.snoc α (t - s)) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_filter] at hβ
    exact mem_layer.mpr ⟨hβ.2, (mem_layer.mp hβ.1).2⟩
  · intro α hα
    obtain ⟨hαs, hαS⟩ := mem_layer.mp hα
    rw [mem_filter, mem_layer, mem_lift, Fin.init_snoc]
    refine ⟨⟨?_, hαS⟩, hαs⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hαs, Nat.add_sub_cancel' hst]
  · intro β hβ
    rw [mem_filter] at hβ
    have hsum := (mem_layer.mp hβ.1).1
    rw [Fin.sum_univ_castSucc] at hsum
    change ∑ i, Fin.init β i + β (Fin.last d) = t at hsum
    rw [hβ.2] at hsum
    rw [← Nat.eq_sub_of_add_eq' hsum]
    exact Fin.snoc_init_self β
  · intro α _
    exact Fin.init_snoc _ _
end Nikodym.LowerBound
