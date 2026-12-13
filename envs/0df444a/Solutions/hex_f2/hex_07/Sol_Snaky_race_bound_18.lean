-- Prove2me | solution 1 for Snaky.race_bound_18
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T13:03:29.605436+00:00
-- url     : https://prove2.me/submissions/189a0837-65a7-46a1-9cd4-87d244285069

import Definitions.hex_35.hex_11.Def_SSubmissionPlaneBound
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Snaky OAI.SnakyPrototype OAI.SnakyPrototype.OrdinaryStrategy in
theorem solution : BigOSpeedrun.Snaky.Bound 18 := by
  refine ⟨cardStrategy CardTable18.getK, fun r M B => cardStrategy_fresh CardTable18.getK r M B,
    fun β hleg => ?_⟩
  have hσ := cardStrategy_fresh CardTable18.getK
  have hleg2 := hleg
  simp only [LegalRepliesBeforeFinal, makerAt] at hleg2
  refine ⟨cardStrategy_wins_18 CardTable18.getK (CTree.all_get CardTable18.tree_ok) 1972
      ⟨1, 0, 0, 1, 0, 0⟩ (planeRootOK_of_rootOK CardTable18.root_ok) CardTable18.root_height β
      hleg, ?_, ?_,
    fun k hk => ⟨?_, ?_⟩⟩
  · rw [playState_fst_card (fun r M B => (hσ r M B).1) 18 β ∅ ∅ 18, Finset.card_empty]
  · exact playState_disjoint_final (fun r M B => (hσ r M B).2) 18 β ∅ ∅ (by omega)
      (fun j hj => playState_disjoint (fun r M B => (hσ r M B).2) 18 β ∅ ∅
        (Finset.disjoint_empty_left ∅) hleg2 j hj)
  · exact playState_disjoint (fun r M B => (hσ r M B).2) 18 β ∅ ∅
      (Finset.disjoint_empty_left ∅) hleg2 k hk
  · rw [playState_snd_card (fun j hj => (hleg2 j hj).2) k hk, Finset.card_empty]
    exact Nat.zero_add k
