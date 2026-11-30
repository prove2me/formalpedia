-- Prove2me | Theorems.hex_00.hex_1d.Thm_Auto_sorted_prefix_lower
-- name    : Auto.sorted_prefix_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:39.288267+00:00
-- url     : https://prove2.me/theorems/001da423-af02-58e2-855b-f80335d97af4
-- title:
--   Auto: sorted prefix lower
-- statement:
--   The Auto construction uses the sorted prefix lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L817-L834
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L817-L834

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

theorem Auto.sorted_prefix_lower {J : ℕ} (d : Fin J → ℝ)
    (hd : ∀ j, 0 ≤ d j) (m : Fin J) :
    ((m.val + 1 : ℕ) : ℝ) * (d (decreasingSort d m)) ^ (2 : ℕ) ≤
      ∑ j ∈ sortedPrefix d m, (d j) ^ (2 : ℕ) := by sorry
