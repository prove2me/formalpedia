-- Prove2me | solution 1 for MMSImpossibility.Goods.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:49.901633+00:00
-- url     : https://prove2.me/submissions/27ea2783-5c7c-41fb-9a5d-b73d65327807

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Theorems.hex_aa.hex_6d.Thm_MMSImpossibility_Goods_pq_structure
import Theorems.hex_a5.hex_e2.Thm_MMSImpossibility_Goods_label_sets

open MMSImpossibility.Goods

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (hinj : Function.Injective σ)
    (A : Fin (n + 5 * kOf n) → Fin n)
    (hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i))
    (p q : Fin (n + 5 * kOf n)) (hp : decode n (kOf n) p = Good.P)
    (hq : decode n (kOf n) q = Good.Q) :
    (labelSet (σ (A q)) \ Fset (bundle A (A p)) (bundle A (A q))).card
        ≤ dCount (labelSet (σ (A q))) (bundle A (A q)) ∧
      gCount (bundle A (A p)) (bundle A (A q))
        ≤ dCount (labelSet (σ (A q))) (bundle A (A q)) := by
  obtain ⟨_, hXY, hFg⟩ := pq_structure n hn σ hσ hinj A hA p q hp hq
  set BP := bundle A (A p)
  set BQ := bundle A (A q)
  set SQ := labelSet (σ (A q))
  have hSQ : SQ.card = kOf n := ((label_sets n hn).1 _ (hσ (A q))).1
  -- I_Q ⊆ S_Q ∩ F
  have hIF : IQ SQ BQ ⊆ Fset BP BQ := by
    intro j hj
    simp only [IQ, Finset.mem_filter] at hj
    have hY : Contains (BP ∪ BQ) (Good.Y j) := by
      obtain ⟨g, hg, hgd⟩ := hj.2
      exact ⟨g, Finset.mem_union_right _ hg, hgd⟩
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hXY j).2 hY, hY⟩
  have hIS : IQ SQ BQ ⊆ SQ := Finset.filter_subset _ _
  have hd : dCount SQ BQ = kOf n - (IQ SQ BQ).card := rfl
  have hcardI : (IQ SQ BQ).card ≤ (Fset BP BQ).card := Finset.card_le_card hIF
  have hsub : SQ \ Fset BP BQ ⊆ SQ \ IQ SQ BQ := Finset.sdiff_subset_sdiff le_rfl hIF
  have hsd : (SQ \ IQ SQ BQ).card = SQ.card - (IQ SQ BQ).card := Finset.card_sdiff_of_subset hIS
  refine ⟨?_, ?_⟩
  · have := Finset.card_le_card hsub; rw [hd]; omega
  · rw [hd]; omega
