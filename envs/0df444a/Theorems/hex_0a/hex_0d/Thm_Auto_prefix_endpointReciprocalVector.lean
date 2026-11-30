-- Prove2me | Theorems.hex_0a.hex_0d.Thm_Auto_prefix_endpointReciprocalVector
-- name    : Auto.prefix_endpointReciprocalVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:58.642671+00:00
-- url     : https://prove2.me/theorems/0a0d4a49-c5d8-58d4-9aca-b8f02cc92b28
-- title:
--   Auto: prefix endpoint Reciprocal Vector
-- statement:
--   The Auto construction uses the prefix endpoint Reciprocal Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1751-L1765
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1751-L1765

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

theorem Auto.prefix_endpointReciprocalVector (m k : ℕ) (hk : k ≤ m) (hlt : k < m) :
    prefixSum (endpointReciprocalVector m) k hk =
      1 / 2 - (2 : ℝ) ^ (m - k) / (2 : ℝ) ^ (m + 1) := by sorry
