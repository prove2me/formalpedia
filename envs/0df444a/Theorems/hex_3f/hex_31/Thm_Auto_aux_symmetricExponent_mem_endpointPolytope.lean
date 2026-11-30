-- Prove2me | Theorems.hex_3f.hex_31.Thm_Auto_aux_symmetricExponent_mem_endpointPolytope
-- name    : Auto.aux_symmetricExponent_mem_endpointPolytope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:21:12.853028+00:00
-- url     : https://prove2.me/theorems/3f31be9c-c577-54e4-ae92-0c27cd153fca
-- title:
--   Auto: aux symmetric Exponent mem endpoint Polytope
-- statement:
--   The symmetric reciprocal vector is in the endpoint polytope.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1883-L1919
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1883-L1919

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_symmetricExponent_mem_endpointPolytope {m : ℕ} (hm : 2 ≤ m) :
    (fun _ : Fin m ↦ (2 * m : ℝ)⁻¹) ∈ endpointPolytope m := by sorry
