-- Prove2me | solution 1 for LiebMarcus.choose_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:40:36.717224+00:00
-- url     : https://prove2.me/submissions/54c9e566-36c8-419b-a386-c0c38c363183

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution : ∀ a b : Nat, a < b → choose a b = 0 := by
  intro a
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero => omega
    | succ b' => rfl
  | succ a' iha =>
    intro b hb
    cases b with
    | zero => omega
    | succ b' =>
      simp only [choose]
      rw [iha b' (by omega), iha (b' + 1) (by omega)]
