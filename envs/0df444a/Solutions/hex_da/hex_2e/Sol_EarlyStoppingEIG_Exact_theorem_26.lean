-- Prove2me | solution 1 for EarlyStoppingEIG.Exact.theorem_26
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:12:08.291428+00:00
-- url     : https://prove2.me/submissions/1cd78140-b98b-4d23-a20d-d5b5a6921716
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_73.hex_16.Thm_EarlyStoppingEIG_Exact_lemma_6
import Theorems.hex_2f.hex_d7.Thm_EarlyStoppingEIG_Exact_lemma_10
import Theorems.hex_67.hex_b5.Thm_EarlyStoppingEIG_Exact_theorem_25

section
namespace EarlyStoppingEIG.Exact

theorem chk_theorem_26 (P : Parameters) (input : Bool) (E : Execution P)
    (run : IsExecution P input E)
    : BroadcastValidity P E input ∧ BroadcastAgreement P E ∧ BroadcastTermination P E ∧
    ∀ i, Honest P E i → HaltsBy P E i (min ((faulty P E).card + 2) (P.t + 1)) := by
  have h6 := lemma_6 P input E run
  refine ⟨lemma_10 P input E run, theorem_25 P input E run, ?_, h6⟩
  intro i hi
  obtain ⟨r, b, _, h⟩ := h6 i hi
  exact ⟨r, b, h⟩

end EarlyStoppingEIG.Exact
end

theorem solution : type_of% @EarlyStoppingEIG.Exact.chk_theorem_26 := @EarlyStoppingEIG.Exact.chk_theorem_26
