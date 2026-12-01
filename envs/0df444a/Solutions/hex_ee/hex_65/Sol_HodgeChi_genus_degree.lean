-- Prove2me | solution 1 for HodgeChi.genus_degree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:22.510443+00:00
-- url     : https://prove2.me/submissions/82b610d3-f3f9-451b-8515-96af1d72de3d

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (m : ℕ) : pg m 1 = m * (m - 1) / 2 := by
  unfold pg; exact Nat.choose_two_right m
end HodgeChi
