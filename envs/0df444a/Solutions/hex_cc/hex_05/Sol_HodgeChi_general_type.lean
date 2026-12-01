-- Prove2me | solution 1 for HodgeChi.general_type
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:08.164537+00:00
-- url     : https://prove2.me/submissions/cee85545-124b-423a-b5eb-9e4828538e72

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (m n : ℕ) (h : n + 2 ≤ m) : 2 ≤ pg m n := by
  unfold pg
  have hval : (n + 2).choose (n + 1) = n + 2 := by
    have hs := (Nat.choose_symm (show n + 1 ≤ n + 2 by omega)).symm
    rw [show (n + 2) - (n + 1) = 1 by omega, Nat.choose_one_right] at hs
    exact hs
  have hmono := Nat.choose_le_choose (n + 1) h
  omega
end HodgeChi
