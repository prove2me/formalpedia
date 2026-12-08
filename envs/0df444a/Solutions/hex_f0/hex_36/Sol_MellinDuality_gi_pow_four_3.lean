-- Prove2me | solution 3 for MellinDuality.gi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:33.437002+00:00
-- url     : https://prove2.me/submissions/4ddef2ba-db48-496a-aac5-0b688ed15bf0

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
