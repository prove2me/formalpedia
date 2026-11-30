-- Prove2me | Theorems.hex_0a.hex_33.Thm_Auto_aux_memW0_neg
-- name    : Auto.aux_memW0_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:29.071759+00:00
-- url     : https://prove2.me/theorems/0a337e31-9f64-414c-83d8-2c57dcef112d
-- title:
--   Auto: aux mem W0 neg
-- statement:
--   Auxiliary for Proposition `Auto.monotonicityK`, formalized as
--   `monotonicityK`.
--   It supplies the closure of `W₀` under negation needed to form the kernel
--   difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9911-L9919
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9911-L9919

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_neg {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f : E → ℝ} (hf : MemW0 f) :
    MemW0 (fun x => -f x) := by sorry
