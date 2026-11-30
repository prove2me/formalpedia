-- Prove2me | Theorems.hex_36.hex_3f.Thm_Auto_coordinatePerm_apply_index
-- name    : Auto.coordinatePerm_apply_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:21:14.054129+00:00
-- url     : https://prove2.me/theorems/363f14bf-5356-5d78-9dc9-4d4e51e439ad
-- title:
--   Auto: coordinate Perm apply index
-- statement:
--   The Auto construction uses the coordinate Perm apply index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1932-L1935
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1932-L1935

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
public import Theorems.hex_be.hex_48.Thm_Auto_aux_aToLambda_coordinatePerm_apply_index

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.coordinatePerm_apply_index {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : rteRealVector n) (i : Fin n) :
    coordinatePerm π x (π i) = x i := by sorry
