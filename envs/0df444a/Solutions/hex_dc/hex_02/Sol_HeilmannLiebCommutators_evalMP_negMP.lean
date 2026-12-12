-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMP_negMP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:06:41.142052+00:00
-- url     : https://prove2.me/submissions/68a9c5d8-5b3b-4790-96d8-76f6a286ef7e

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (p : List (Int × List Nat)) :
    evalMP env (negMP p) = -(evalMP env p) := by
  induction p with
  | nil => simp [negMP, evalMP]
  | cons tm ts ih =>
    rcases tm with ⟨c, m⟩
    simp only [negMP, List.map_cons, evalMP] at ih ⊢
    rw [ih, Int.neg_mul]
    omega
