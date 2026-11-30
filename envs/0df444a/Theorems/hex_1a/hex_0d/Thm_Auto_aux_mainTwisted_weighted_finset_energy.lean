-- Prove2me | Theorems.hex_1a.hex_0d.Thm_Auto_aux_mainTwisted_weighted_finset_energy
-- name    : Auto.aux_mainTwisted_weighted_finset_energy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:20.77214+00:00
-- url     : https://prove2.me/theorems/1a0d9c3f-1a71-54c6-943b-38f787e387f9
-- title:
--   Auto: aux main Twisted weighted finset energy
-- statement:
--   The Auto construction uses the aux main Twisted weighted finset energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12611-L12683
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12611-L12683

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

theorem Auto.aux_mainTwisted_weighted_finset_energy {ι : Type*} [Fintype ι] {J : ℕ}
    (a : ι → Fin J → ℝ≥0∞) (v B : ι → ℝ≥0∞) (P : ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvt : ∀ i, v i ≠ ∞)
    (henergy : ∀ i, ∑ j, (a i j) ^ 2 ≤ B i * P) :
    ∑ j, (∑ i, a i j) ^ 2 ≤
      (∑ i, (v i)⁻¹) * ((∑ i, v i * B i) * P) := by sorry
