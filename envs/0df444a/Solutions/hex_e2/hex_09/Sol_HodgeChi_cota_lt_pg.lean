-- Prove2me | solution 1 for HodgeChi.cota_lt_pg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:44.267281+00:00
-- url     : https://prove2.me/submissions/a16ca412-f1ac-4b59-8d83-f66cee685f64

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (m : ℕ) (hm : 4 ≤ m) : m - 2 < pg m 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    unfold pg at ih ⊢
    rw [Nat.choose_succ_succ' n 2]
    have h2 : 1 ≤ n.choose 2 := Nat.choose_pos (by omega)
    omega
end HodgeChi
