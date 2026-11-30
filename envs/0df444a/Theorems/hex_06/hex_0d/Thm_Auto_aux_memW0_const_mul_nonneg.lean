-- Prove2me | Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg
-- name    : Auto.aux_memW0_const_mul_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:19:57.397979+00:00
-- url     : https://prove2.me/theorems/060d1f9d-f49a-5493-a15c-3e6ff506ae23
-- title:
--   Auto: aux mem W0 const mul nonneg
-- statement:
--   A nonnegative scalar multiple of a Wiener-space function is again in the
--   Wiener space.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2344-L2348
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2344-L2348

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_memW0_const_mul_nonneg {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : MemW0 f) (c : ℝ) (hc : 0 ≤ c) :
    MemW0 (fun x => c * f x) := by sorry
