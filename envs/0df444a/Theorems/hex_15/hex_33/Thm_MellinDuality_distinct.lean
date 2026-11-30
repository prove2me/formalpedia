-- Prove2me | Theorems.hex_15.hex_33.Thm_MellinDuality_distinct
-- name    : MellinDuality.distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T00:52:30.515145+00:00
-- url     : https://prove2.me/theorems/15335d71-1223-563b-a20d-0883763b4771
-- title:
--   Mellin Duality: distinct
-- statement:
--   The values `0, 1, i, -1, -i` are pairwise distinct (as `simp` lemmas).
--
--   Source: https://github.com/jkfarland-bot/MellinDuality/blob/1a5228293f894c9779404d39808b250705e30137/MellinDuality/Basic.lean#L72-L78
-- source:
--   https://github.com/jkfarland-bot/MellinDuality/blob/1a5228293f894c9779404d39808b250705e30137/MellinDuality/Basic.lean#L72-L78

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_53.hex_ec.Def_MellinDuality_Basic
set_option autoImplicit true
@[expose] public section
public section
open MellinDuality

theorem MellinDuality.distinct :
    ((1 : GaussianInt) = gi ↔ False) ∧ ((1 : GaussianInt) = -1 ↔ False) ∧
    ((1 : GaussianInt) = -gi ↔ False) ∧ (gi = 1 ↔ False) ∧ (gi = -1 ↔ False) ∧
    (gi = -gi ↔ False) ∧ ((-1 : GaussianInt) = 1 ↔ False) ∧ ((-1 : GaussianInt) = gi ↔ False) ∧
    ((-1 : GaussianInt) = -gi ↔ False) ∧ (-gi = 1 ↔ False) ∧ (-gi = gi ↔ False) ∧
    (-gi = (-1 : GaussianInt) ↔ False) := by sorry
