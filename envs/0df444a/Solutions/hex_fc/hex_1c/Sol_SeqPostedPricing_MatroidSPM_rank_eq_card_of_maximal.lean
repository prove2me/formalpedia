-- Prove2me | solution 1 for SeqPostedPricing.MatroidSPM.rank_eq_card_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:36:04.010169+00:00
-- url     : https://prove2.me/submissions/2a91cd14-cdd9-4ad6-a8d2-44b977ec98c0

import Definitions.hex_12.hex_ad.Def_SeqPostedPricing_MatroidSPM_IsMatroid
import Definitions.hex_23.hex_88.Def_SeqPostedPricing_MatroidSPM_rank

open SeqPostedPricing.MatroidSPM

theorem solution {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (S B : Finset (Fin n)) (hBS : B ⊆ S) (hB : Feas B)
    (hmax : ∀ e ∈ S, e ∉ B → ¬ Feas (insert e B)) :
    B.card = rank Feas S := by
  classical
  apply Nat.le_antisymm
  · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hB⟩)
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hAS, hA⟩ := Finset.mem_filter.mp hA
    have hAS := Finset.mem_powerset.mp hAS
    by_contra h
    obtain ⟨e, he, hnew⟩ := hmat.2 A B hA hB (Nat.lt_of_not_ge h)
    obtain ⟨heA, heB⟩ := Finset.mem_sdiff.mp he
    exact hmax e (hAS heA) heB hnew
