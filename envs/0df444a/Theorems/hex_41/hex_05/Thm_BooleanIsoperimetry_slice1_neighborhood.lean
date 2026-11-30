-- Prove2me | Theorems.hex_41.hex_05.Thm_BooleanIsoperimetry_slice1_neighborhood
-- name    : BooleanIsoperimetry.slice1_neighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:17:57.046121+00:00
-- url     : https://prove2.me/theorems/41050330-263e-42dd-8fcc-680d0d3168ab
-- title:
--   Boolean Isoperimetry: slice1 neighborhood
-- statement:
--   The Boolean Isoperimetry construction uses the slice1 neighborhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/Cube.lean#L434-L474
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/Cube.lean#L434-L474

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_0c.hex_51.Def_LeanPool_BooleanIsoperimetry_Cube
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry

theorem BooleanIsoperimetry.slice1_neighborhood {n : ℕ} (A : Finset (Cube (n + 1))) :
    slice1 (neighborhood 1 A) = neighborhood 1 (slice1 A) ∪ slice0 A := by sorry
