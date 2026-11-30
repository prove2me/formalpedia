-- Prove2me | solution 1 for Erdos274.divisorClosure_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:26.764853+00:00
-- url     : https://prove2.me/submissions/0a86d4c6-360c-4fda-b7e2-48fdf757b13f

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution : divisorClosure ∅ = ∅ := by
  simp [divisorClosure]
end Erdos274
