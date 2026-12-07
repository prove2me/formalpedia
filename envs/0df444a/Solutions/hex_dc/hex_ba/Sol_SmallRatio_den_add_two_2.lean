-- Prove2me | solution 2 for SmallRatio.den_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:34.646034+00:00
-- url     : https://prove2.me/submissions/faf0488c-2557-47f9-aa75-d741f818486b

module
public import Definitions.hex_7b.hex_65.Def_SmallRatio_Defs
public import Definitions.hex_ce.hex_e4.Def_SmallRatio_Euclid
set_option autoImplicit true
@[expose] public section
public section
open SmallRatio
open Finset
variable {k h : ℕ}
theorem solution (j : ℕ) :
    den k h (j + 2) = rem k h j / rem k h (j + 1) * den k h (j + 1) + den k h j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
