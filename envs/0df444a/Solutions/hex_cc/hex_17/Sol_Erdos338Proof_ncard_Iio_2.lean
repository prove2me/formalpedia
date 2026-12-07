-- Prove2me | solution 2 for Erdos338Proof.ncard_Iio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:46.308757+00:00
-- url     : https://prove2.me/submissions/56625003-123f-4916-9671-635955ad0f7a

module
public import Definitions.hex_bd.hex_29.Def_Erdos338_Pairs
public import Definitions.hex_d9.hex_f7.Def_Erdos338_Residue
public import Definitions.hex_bd.hex_af.Def_Erdos338_Shift
public import Definitions.hex_ef.hex_0e.Def_Erdos338_Main
set_option autoImplicit true
@[expose] public section
public section
open Finset
open scoped Nat
open Erdos338Proof
theorem solution (b : ℕ) : (Set.Iio b).ncard = b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
