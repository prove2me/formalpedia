-- Prove2me | Theorems.hex_1b.hex_96.Thm_Auto_finite_rpow_norm_le_sqroot
-- name    : Auto.finite_rpow_norm_le_sqroot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:26.081464+00:00
-- url     : https://prove2.me/theorems/1b960dd1-4679-5d1c-b051-c69ba5e77329
-- title:
--   Auto: finite rpow norm le sqroot
-- statement:
--   The Auto construction uses the finite rpow norm le sqroot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1077-L1144
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1077-L1144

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

theorem Auto.finite_rpow_norm_le_sqroot {J : ℕ} (d : Fin J → ℝ)
    (hd : ∀ i, 0 ≤ d i) {r : ℝ} (hr : 2 ≤ r) :
    (∑ i, d i ^ r) ^ (1 / r) ≤
      (∑ i, d i ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) := by sorry
