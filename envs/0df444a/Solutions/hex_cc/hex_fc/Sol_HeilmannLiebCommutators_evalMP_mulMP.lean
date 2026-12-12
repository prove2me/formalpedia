-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMP_mulMP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:07:03.773097+00:00
-- url     : https://prove2.me/submissions/4f35ee16-6a57-4dbb-ad86-9921fbdffe1d

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_af.hex_5a.Thm_HeilmannLiebCommutators_evalMP_addMP
import Theorems.hex_92.hex_3e.Thm_HeilmannLiebCommutators_evalMP_mulTermMP

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (p q : List (Int × List Nat)) :
    evalMP env (mulMP p q) = evalMP env p * evalMP env q := by
  induction p with
  | nil => simp [mulMP, evalMP]
  | cons tm ts ih =>
    rcases tm with ⟨c, m⟩
    simp only [mulMP, evalMP, evalMP_addMP, evalMP_mulTermMP, ih, Int.add_mul]
