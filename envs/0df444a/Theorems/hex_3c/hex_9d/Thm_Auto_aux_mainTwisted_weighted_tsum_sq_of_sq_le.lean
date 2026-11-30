-- Prove2me | Theorems.hex_3c.hex_9d.Thm_Auto_aux_mainTwisted_weighted_tsum_sq_of_sq_le
-- name    : Auto.aux_mainTwisted_weighted_tsum_sq_of_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:18.216136+00:00
-- url     : https://prove2.me/theorems/3c9d6cd5-6e2a-549c-af3b-9d6eab06d949
-- title:
--   Auto: aux main Twisted weighted tsum sq of sq le
-- statement:
--   The Auto construction uses the aux main Twisted weighted tsum sq of sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12188-L12245
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12188-L12245

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real

theorem Auto.aux_mainTwisted_weighted_tsum_sq_of_sq_le {J : ℕ}
    (a : ℕ → Fin J → ℝ≥0∞) (u : ℕ → ℝ≥0∞) (e : ℕ → Fin J → ℝ≥0∞)
    (h : ∀ q j, (a q j) ^ 2 ≤ u q * e q j) :
    ∑ j, (∑' q, a q j) ^ 2 ≤
      (∑' q, u q) * ∑' q, ∑ j, e q j := by sorry
