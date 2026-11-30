-- Prove2me | solution 1 for Annulus.greedy_select
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:42.047793+00:00
-- url     : https://prove2.me/submissions/4f045272-1905-449e-b583-c173f5b38ed0

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution {α : Type*} (B : Finset α) (h : α → ℝ) (R : α → Set Plane) :
    ∃ V ⊆ B, (↑V : Set α).PairwiseDisjoint R ∧
      ∀ k ∈ B, ∃ j ∈ V, h k ≤ h j ∧ (j = k ∨ (R j ∩ R k).Nonempty) := by
  classical
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  obtain ⟨j, hjB, hjmax⟩ := B.exists_max_image h hne
  set B' := (B.erase j).filter fun k => Disjoint (R k) (R j)
  have hcard : B'.card < n := by
    rw [← hn]
    calc B'.card ≤ (B.erase j).card := Finset.card_filter_le _ _
      _ < B.card := Finset.card_erase_lt_of_mem hjB
  obtain ⟨V', hV'B, hV'disj, hV'cov⟩ := ih _ hcard B' rfl
  refine ⟨insert j V', ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hjB
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hV'B hk))
  · rw [Finset.coe_insert]
    refine hV'disj.insert fun k hk _ => ?_
    exact (Finset.mem_filter.1 (hV'B hk)).2.symm
  · intro k hk
    by_cases hkj : k = j
    · exact ⟨j, Finset.mem_insert_self _ _, by rw [hkj], Or.inl hkj.symm⟩
    by_cases hdisj : Disjoint (R k) (R j)
    · have hkB' : k ∈ B' := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hkj, hk⟩, hdisj⟩
      obtain ⟨j', hj', h1, h2⟩ := hV'cov k hkB'
      exact ⟨j', Finset.mem_insert_of_mem hj', h1, h2⟩
    · refine ⟨j, Finset.mem_insert_self _ _, hjmax k hk, Or.inr ?_⟩
      rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
      rwa [Set.inter_comm]
end Annulus
