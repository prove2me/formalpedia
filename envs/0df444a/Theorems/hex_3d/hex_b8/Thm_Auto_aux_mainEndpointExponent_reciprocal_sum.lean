-- Prove2me | Theorems.hex_3d.hex_b8.Thm_Auto_aux_mainEndpointExponent_reciprocal_sum
-- name    : Auto.aux_mainEndpointExponent_reciprocal_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:46.820815+00:00
-- url     : https://prove2.me/theorems/3db82ba6-5577-5970-b6de-03a81c90b79f
-- title:
--   Auto: aux main Endpoint Exponent reciprocal sum
-- statement:
--   The permutation endpoint exponents have reciprocal sum `1 / 2`, as required
--   to package their literal averages on `L²`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2741-L2765
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2741-L2765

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

theorem Auto.aux_mainEndpointExponent_reciprocal_sum {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    ∑ i, (mainEndpointExponent n (π i))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by sorry
