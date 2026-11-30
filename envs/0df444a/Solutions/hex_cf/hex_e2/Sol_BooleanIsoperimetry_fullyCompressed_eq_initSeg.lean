-- Prove2me | solution 1 for BooleanIsoperimetry.fullyCompressed_eq_initSeg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:34:28.138862+00:00
-- url     : https://prove2.me/submissions/195aa605-f360-4756-bf01-e3455755350b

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
public import Theorems.hex_10.hex_2b.Thm_BooleanIsoperimetry_downwardClosed_eq_initSeg
public import Theorems.hex_7c.hex_35.Thm_BooleanIsoperimetry_lowerLevelSaturated_colexFixed_is_downClosed


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open scoped FinsetFamily
open Finset
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution {N : ℕ} (A : Finset (Cube N))
    (h : IsFullyCompressed A) : A = simplicialInitSeg N A.card :=
  downwardClosed_eq_initSeg
    (lowerLevelSaturated_colexFixed_is_downClosed A h.1 h.2)
end BooleanIsoperimetry
