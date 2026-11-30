-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_optimal_root_fragment_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:03.072349+00:00
-- url     : https://prove2.me/submissions/86cebf53-1f1f-4f0d-ba82-3d1abd16ccc4

import Mathlib
import Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree

open FoundationsML.MultiClass FoundationsML.MultiClass.CostTree

theorem solution (F : CostTree → ℝ) (hleaf : ∀ c, F (CostTree.leaf c) = c)
    (hnode : ∀ c l r, F (CostTree.node c l r) = min c (F l + F r)) (T : CostTree) :
    (∀ T' : CostTree, IsPruning T' T → F T ≤ leafCost T') ∧
      ∃ T' : CostTree, IsPruning T' T ∧ leafCost T' = F T := by
  induction T with
  | leaf c =>
    refine ⟨fun T' h => ?_, ⟨CostTree.leaf c, IsPruning.leaf c, by simp [leafCost, hleaf]⟩⟩
    cases h
    simp [leafCost, hleaf]
  | node c l r ihl ihr =>
    obtain ⟨hl1, Tl, hTl, eTl⟩ := ihl
    obtain ⟨hr1, Tr, hTr, eTr⟩ := ihr
    refine ⟨fun T' h => ?_, ?_⟩
    · rw [hnode]
      cases h with
      | collapse => simp [leafCost]
      | node _ hl hr =>
        simp only [leafCost]
        exact (min_le_right _ _).trans (add_le_add (hl1 _ hl) (hr1 _ hr))
    · rw [hnode]
      by_cases hc : c ≤ F l + F r
      · exact ⟨CostTree.leaf c, IsPruning.collapse c l r, by simp [leafCost, min_eq_left hc]⟩
      · push Not at hc
        exact ⟨CostTree.node c Tl Tr, IsPruning.node c hTl hTr,
          by simp [leafCost, eTl, eTr, min_eq_right hc.le]⟩
