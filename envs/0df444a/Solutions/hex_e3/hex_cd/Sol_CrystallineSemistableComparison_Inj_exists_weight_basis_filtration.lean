-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.exists_weight_basis_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:40.399023+00:00
-- url     : https://prove2.me/submissions/468ff590-31cb-40f6-b87d-f71873eb37e4

import Mathlib
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
open Submodule
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (F : ℕ → Set H) (N : ℕ) (hN : ∀ j, N ≤ j → ∀ x ∈ F j, x = 0) :
    ∀ i, ∃ (s : Set H) (w : H → ℕ), LinearIndepOn K id s ∧
      (∀ v ∈ s, v ∈ F (w v) ∧ N - i ≤ w v) ∧
      ∀ j, N - i ≤ j → F j ⊆ span K {v | v ∈ s ∧ j ≤ w v} := by
  intro i
  induction i with
  | zero =>
    refine ⟨∅, fun _ => 0, linearIndepOn_empty K id, by simp, ?_⟩
    intro j hj x hx
    rw [hN j (by omega) x hx]
    exact zero_mem _
  | succ i ih =>
    obtain ⟨s, w, hli, hs, hspan⟩ := ih
    by_cases hi : N - (i + 1) = N - i
    · exact ⟨s, w, hli, fun v hv => by rw [hi]; exact hs v hv, fun j hj => hspan j (hi ▸ hj)⟩
    obtain ⟨b, hbt, hsb, htb, hlib⟩ :=
      exists_linearIndepOn_extension hli (Set.subset_union_left : s ⊆ s ∪ F (N - (i + 1)))
    classical
    refine ⟨b, fun v => if v ∈ s then w v else N - (i + 1), hlib, ?_, ?_⟩
    · intro v hv
      by_cases h : v ∈ s
      · simp only [h, if_true]
        exact ⟨(hs v h).1, by have := (hs v h).2; omega⟩
      · simp only [h, if_false]
        refine ⟨?_, le_rfl⟩
        rcases hbt hv with h' | h'
        · exact absurd h' h
        · exact h'
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with hjk | hlt
      · subst hjk
        intro x hx
        have hx' : x ∈ span K (id '' b) := htb ⟨x, Or.inr hx, rfl⟩
        rw [Set.image_id] at hx'
        refine span_mono ?_ hx'
        intro v hv
        refine ⟨hv, ?_⟩
        by_cases h : v ∈ s
        · simp only [h, if_true]
          have := (hs v h).2
          omega
        · simp [h]
      · have hj' : N - i ≤ j := by omega
        refine (hspan j hj').trans (span_mono ?_)
        rintro v ⟨hv, hw⟩
        exact ⟨hsb hv, by simp [hv, hw]⟩
end CrystallineSemistableComparison.Inj
