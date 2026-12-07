-- Prove2me | solution 2 for BandParity.gi_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.594024+00:00
-- url     : https://prove2.me/submissions/b34177b4-163c-49ca-80f7-81b3ba21c3be

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_60.hex_c5.Def_BandParity_Basic
set_option autoImplicit true
@[expose] public section
public section
open BandParity
theorem solution : gi ^ 2 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
