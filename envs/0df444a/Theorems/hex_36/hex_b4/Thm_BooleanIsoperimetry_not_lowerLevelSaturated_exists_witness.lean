-- Prove2me | Theorems.hex_36.hex_b4.Thm_BooleanIsoperimetry_not_lowerLevelSaturated_exists_witness
-- name    : BooleanIsoperimetry.not_lowerLevelSaturated_exists_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:25:11.615775+00:00
-- url     : https://prove2.me/theorems/36b4feac-26cf-4584-939f-07e7213e0848
-- title:
--   Boolean Isoperimetry: not lower Level Saturated exists witness
-- statement:
--   Direct witness form of lower-level-saturation failure.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/Compression.lean#L1395-L1402
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/Compression.lean#L1395-L1402

module
public import Definitions.hex_1e.hex_18.Def_LeanPool_BooleanIsoperimetry_SimplicialCompression
public import Definitions.hex_76.hex_50.Def_LeanPool_BooleanIsoperimetry_LayerWindows
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_81.hex_94.Def_LeanPool_BooleanIsoperimetry_Compression
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open scoped FinsetFamily
open Finset
open BooleanIsoperimetry

theorem BooleanIsoperimetry.not_lowerLevelSaturated_exists_witness {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card := by sorry
