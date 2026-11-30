-- Prove2me | Theorems.hex_1f.hex_af.Thm_split_density
-- name    : split_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:02:08.935964+00:00
-- url     : https://prove2.me/theorems/1faff2c8-0e87-4b06-a9fb-1c2953e039b1
-- title:
--   split density: split density
-- statement:
--   The split density construction uses the split density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YaelDillies/forbidden-matrix/blob/b2687f196ca1542408cd2d2460013f084bfda3df/ForbiddenMatrix/ExtremalFunction.lean#L204-L235
-- source:
--   https://github.com/YaelDillies/forbidden-matrix/blob/b2687f196ca1542408cd2d2460013f084bfda3df/ForbiddenMatrix/ExtremalFunction.lean#L204-L235

module
public import Definitions.hex_1f.hex_51.Def_ScoutForbiddenMatrixContainment
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Definitions.hex_6c.hex_9a.Def_ForbiddenMatrix_ExtremalFunction
set_option autoImplicit true
@[expose] public section
public section
open Finset
variable {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ] {m n : ℕ}
  {P : α → β → Prop}

theorem split_density {n : ℕ} (M : Fin n → Fin n → Prop) (Pred : Fin n → Fin n → Prop) :
    let M1 (i j : Fin n) : Prop := M i j ∧  (Pred i j);
    let M2 (i j : Fin n) : Prop := M i j ∧ ¬ (Pred i j);
    density M = density M1 + density M2 := by sorry
