-- Prove2me | Theorems.hex_12.hex_a2.Thm_Auto_aux_jumpBoundRhsRewrite
-- name    : Auto.aux_jumpBoundRhsRewrite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:52.302128+00:00
-- url     : https://prove2.me/theorems/12a273b6-fe6c-5982-bc66-3641616773de
-- title:
--   Auto: aux jump Bound Rhs Rewrite
-- statement:
--   The Auto construction uses the aux jump Bound Rhs Rewrite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5830-L5850
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5830-L5850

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

theorem Auto.aux_jumpBoundRhsRewrite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (C G : ℝ) (hC : 0 ≤ C)
    (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    ENNReal.ofReal C * ENNReal.ofReal G *
        ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
      ENNReal.ofReal
          (C * (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal) ^ 2) *
        ENNReal.ofReal G := by sorry
