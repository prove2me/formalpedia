-- Prove2me | Theorems.hex_03.hex_f0.Thm_Submission_rollUp_succ
-- name    : Submission.rollUp_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:19:55.909219+00:00
-- url     : https://prove2.me/theorems/03f0d144-10cb-4287-a9fa-afc84a68d835
-- title:
--   Submission: roll Up succ
-- statement:
--   Unfolding lemma for `Submission.rollUp`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L27-L29
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L27-L29

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ

set_option autoImplicit true
@[expose] public section

theorem Submission.rollUp_succ (a : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    Submission.rollUp a T (n + 1) =
      Real.sqrt (1 + a 1 * Submission.rollUp (fun k => a (k + 1)) T n) := by sorry
