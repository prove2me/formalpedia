-- Prove2me | Theorems.hex_0b.hex_be.Thm_Auto_schwartz_eq_zero_of_eLpNorm_eq_zero
-- name    : Auto.schwartz_eq_zero_of_eLpNorm_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:18.934377+00:00
-- url     : https://prove2.me/theorems/0bbed0ce-267d-5b96-b8db-7417e9d5ba2a
-- title:
--   Auto: schwartz eq zero of e Lp Norm eq zero
-- statement:
--   The Auto construction uses the schwartz eq zero of e Lp Norm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2093-L2099
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2093-L2099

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

theorem Auto.schwartz_eq_zero_of_eLpNorm_eq_zero {n : ℕ}
    (f : SchwartzMap (rteRealVector n) ℝ) (p : ℝ≥0∞) (hp : p ≠ 0)
    (h : eLpNorm f p volume = 0) : f = 0 := by sorry
