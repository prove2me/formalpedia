-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.inductive_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:44.22382+00:00
-- url     : https://prove2.me/submissions/b4db5858-fbcb-4d79-884d-f09c464256b9

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
import Theorems.hex_42.hex_0f.Thm_MajorityDepthThree_Exact_Cover_coverValue_basic
import Theorems.hex_d3.hex_b1.Thm_MajorityDepthThree_Exact_Cover_case_unit
import Theorems.hex_e8.hex_64.Thm_MajorityDepthThree_Exact_Cover_dispatch_reduced

set_option autoImplicit false

namespace MajorityDepthThree.Exact.DISPIAux

theorem dispi_mono_eq {α : Type} [DecidableEq α] {F : CNF α} (hm : Monotone F)
    {c : Clause α} (hc : c ∈ F) : c = (c.1, (∅ : Finset α)) := by
  rcases c with ⟨c1, c2⟩
  have := hm _ hc
  simp only at this
  simp [this]

theorem dispi_mem_trans {α : Type} [DecidableEq α] {V : Finset α} {F : CNF α} {S : Finset α} :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  classical
  unfold transversals
  simp [Finset.mem_filter, Finset.mem_powerset]

theorem dispi_holds_mono {α : Type} [DecidableEq α] {c : Clause α} (hc : c.2 = ∅) {S : Finset α} :
    c.Holds S ↔ (S ∩ c.1).Nonempty := by
  unfold Clause.Holds
  simp [hc]

end MajorityDepthThree.Exact.DISPIAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.DISPIAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card) :
    coverValue (transversals V F) r q ≤ coverBudget (twoClauseCount F) * p ^ V.card := by
  classical
  obtain ⟨-, -, -, -, -, hp0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -,
    -, -, -, -⟩ := Cover.constants
  have hbk := hb (twoClauseCount F)
  have hpn : 0 < p ^ V.card := pow_pos hp0 _
  -- empty clause
  by_cases hemp : ∃ c ∈ F, c.1 = ∅
  · obtain ⟨c, hc, hc0⟩ := hemp
    have hT : transversals V F = ∅ := by
      ext S
      simp only [Finset.notMem_empty, iff_false]
      intro hS
      have := (dispi_mem_trans.1 hS).2 c hc
      rw [dispi_holds_mono (hm c hc), hc0] at this
      simp at this
    rw [hT]
    have := (Cover.coverValue_basic (∅ : Family α)).2.2
    simp only [Finset.sum_empty] at this
    nlinarith
  push Not at hemp
  -- unit clause
  by_cases hunit : ∃ c ∈ F, c.1.card = 1
  · obtain ⟨c, hc, hc1⟩ := hunit
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have hcF : (({a} : Finset α), (∅ : Finset α)) ∈ F := by
      rw [← ha, ← dispi_mono_eq hm hc]; exact hc
    have := Cover.case_unit V F hv hm hw hIH a hcF
    nlinarith [hbk.1]
  push Not at hunit
  have h2 : ∀ c ∈ F, 2 ≤ c.1.card := by
    intro c hc
    have h0 : c.1.card ≠ 0 := by
      intro h; exact (hemp c hc).ne_empty (Finset.card_eq_zero.mp h)
    have := hunit c hc
    omega
  -- reduced formula
  set G : CNF α := F.filter (fun c => ∀ c' ∈ F, ¬ (c'.1 ⊂ c.1)) with hG
  have hGsub : G ⊆ F := Finset.filter_subset _ _
  have hmemG : ∀ c, c ∈ G ↔ c ∈ F ∧ ∀ c' ∈ F, ¬ (c'.1 ⊂ c.1) := fun c => by simp [hG]
  -- every clause contains a clause of G
  have hmin : ∀ c ∈ F, ∃ c' ∈ G, c'.1 ⊆ c.1 := by
    intro c hc
    have hne : (F.filter (fun c' => c'.1 ⊆ c.1)).Nonempty := ⟨c, by simp [hc]⟩
    obtain ⟨c', hc', hcmin⟩ := Finset.exists_min_image _ (fun c' : Clause α => c'.1.card) hne
    rw [Finset.mem_filter] at hc'
    refine ⟨c', (hmemG c').2 ⟨hc'.1, ?_⟩, hc'.2⟩
    intro c'' hc'' hss
    have := hcmin c'' (by simp [hc'', hss.subset.trans hc'.2])
    have := Finset.card_lt_card hss
    omega
  have hTG : transversals V G = transversals V F := by
    ext S
    rw [dispi_mem_trans, dispi_mem_trans]
    constructor
    · rintro ⟨hSV, hS⟩
      refine ⟨hSV, fun c hc => ?_⟩
      obtain ⟨c', hc'G, hsub⟩ := hmin c hc
      have := hS c' hc'G
      rw [dispi_holds_mono (hm c' (hGsub hc'G))] at this
      rw [dispi_holds_mono (hm c hc)]
      obtain ⟨x, hx⟩ := this
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, hsub hx.2⟩⟩
    · rintro ⟨hSV, hS⟩
      exact ⟨hSV, fun c hc => hS c (hGsub hc)⟩
  have hcount : twoClauseCount G = twoClauseCount F := by
    unfold twoClauseCount
    congr 1
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2'⟩; exact ⟨hGsub h1, h2'⟩
    · rintro ⟨h1, h2'⟩
      refine ⟨(hmemG c).2 ⟨h1, fun c' hc' hss => ?_⟩, h2'⟩
      have hw2 : c.1.card = 2 := by
        simpa [Clause.width, hm c h1] using h2'
      have := Finset.card_lt_card hss
      have := h2 c' hc'
      omega
  have hvG : ValidCNF V G := fun c hc => hv c (hGsub hc)
  have hmG : Monotone G := fun c hc => hm c (hGsub hc)
  have hwG : Width 3 G := fun c hc => hw c (hGsub hc)
  have hredG : Reduced G := by
    refine ⟨fun c hc => h2 c (hGsub hc), fun c hc c' hc' hss => ?_⟩
    have hcG := (hmemG c).1 hc
    have heq : c'.1 = c.1 := by
      by_contra hne
      exact hcG.2 c' (hGsub hc') (lt_of_le_of_ne hss hne)
    rw [dispi_mono_eq hmG hc', dispi_mono_eq hmG hc, heq]
  have := Cover.dispatch_reduced V G hvG hmG hwG hIH hredG
  rw [hTG, hcount] at this
  exact this
