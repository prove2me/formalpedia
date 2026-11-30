-- Prove2me | Theorems.hex_3f.hex_21.Thm_Auto_aux_nCT_main_ergodic_theorem
-- name    : Auto.aux_nCT_main_ergodic_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:31.136676+00:00
-- url     : https://prove2.me/theorems/3f21c626-cacf-57e2-89f5-42e30bd2c4f5
-- title:
--   Auto: aux n CT main ergodic theorem
-- statement:
--   The Auto construction uses the aux n CT main ergodic theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L6068-L6153
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L6068-L6153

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

theorem Auto.aux_nCT_main_ergodic_theorem {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 2 ^ (n - 1) < r ∨ (n = 2 ∧ 2 ≤ r)) [SigmaFinite μ]
    {T : Fin n → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hT' : ∀ i j x, (T i) (T j x) = (T j) (T i x)) {f : Fin n → X → ℂ}
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    ∀ N, MemLp (nCT.multipleErgodicAverage f T N) 2 μ ∧
    nCT.variationSeminorm (eLpNorm · 2 μ) r (nCT.multipleErgodicAverage f T)
      ≤ ENNReal.ofReal (C_main_ergodic_theorem n r) * ∏ i, eLpNorm (f i) (2 * n) μ := by sorry
