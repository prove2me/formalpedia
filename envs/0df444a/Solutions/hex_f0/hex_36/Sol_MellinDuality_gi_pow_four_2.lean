-- Prove2me | solution 2 for MellinDuality.gi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.010358+00:00
-- url     : https://prove2.me/submissions/1b7077d4-756e-4e57-a2df-c7b31a7f62fe

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_53.hex_ec.Def_MellinDuality_Basic
set_option autoImplicit true
@[expose] public section
public section
open MellinDuality
theorem solution : gi ^ 4 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
