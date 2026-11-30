-- Prove2me | Theorems.hex_41.hex_0e.Thm_Erdos274_SevenClosure_W_image_add
-- name    : Erdos274.SevenClosure.W_image_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:33.291649+00:00
-- url     : https://prove2.me/theorems/410ea1e4-503a-40a1-ad7b-c083d03c2eb3
-- title:
--   Seven Closure: W image add
-- statement:
--   The Seven Closure construction uses the W image add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L255-L257
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L255-L257

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem Erdos274.SevenClosure.W_image_add (s : Finset (ι → ℕ)) (e : ι → ℕ) :
    W r ((s.image (· + e) : Finset (ι → ℕ)) : Set (ι → ℕ)) =
      w r e * ∑ h ∈ s, w r h := by sorry
