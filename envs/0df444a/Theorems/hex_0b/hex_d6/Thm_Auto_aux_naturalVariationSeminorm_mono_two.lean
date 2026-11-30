-- Prove2me | Theorems.hex_0b.hex_d6.Thm_Auto_aux_naturalVariationSeminorm_mono_two
-- name    : Auto.aux_naturalVariationSeminorm_mono_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:27.888661+00:00
-- url     : https://prove2.me/theorems/0bd63a56-9fbe-53e1-a743-7838f82f28c3
-- title:
--   Auto: aux natural Variation Seminorm mono two
-- statement:
--   Finite `ℓ^r` variation is no larger than finite `ℓ²` variation for `r ≥ 2`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1167-L1176
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1167-L1176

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

theorem Auto.aux_naturalVariationSeminorm_mono_two {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r : ℝ} (hr : 2 ≤ r) :
    naturalVariationSeminorm a r ≤ naturalVariationSeminorm a 2 := by sorry
