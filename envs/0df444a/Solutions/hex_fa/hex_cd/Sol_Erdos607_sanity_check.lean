-- Prove2me | solution 1 for Erdos607.sanity_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:31:29.831058+00:00
-- url     : https://prove2.me/submissions/26c8245f-b45c-4813-aaf7-7e99c9e31de2

module
public import Mathlib.Data.Nat.Basic
public import Definitions.hex_6a.hex_a3.Def_Erdos607_Basic

set_option autoImplicit true
@[expose] public section
open Erdos607
namespace Erdos607
theorem _root_.solution (n : ℕ) : n + n = 2 * n := by
  exact (Nat.two_mul n).symm
end Erdos607
