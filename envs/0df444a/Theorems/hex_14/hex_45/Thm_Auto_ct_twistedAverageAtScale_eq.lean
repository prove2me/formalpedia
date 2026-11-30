-- Prove2me | Theorems.hex_14.hex_45.Thm_Auto_ct_twistedAverageAtScale_eq
-- name    : Auto.ct_twistedAverageAtScale_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:16.269828+00:00
-- url     : https://prove2.me/theorems/1445fd8b-2f9d-530e-926d-a7d2d7bdc437
-- title:
--   Auto: ct twisted Average At Scale eq
-- statement:
--   The Auto construction uses the ct twisted Average At Scale eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5451-L5465
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5451-L5465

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

theorem Auto.ct_twistedAverageAtScale_eq {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : Fin n → Auto.ctRealVector n → ℝ) :
    Auto.ctTwistedAverageAtScale t
      Auto.ctUnitIntervalKernel f =
      Auto.rteTwistedAverageAtScale t unitIntervalKernel f := by sorry
