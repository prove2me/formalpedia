-- Prove2me | Theorems.hex_03.hex_7e.Thm_Auto_aux_mainTwisted_weighted_tsum_energy_bound
-- name    : Auto.aux_mainTwisted_weighted_tsum_energy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:17.102249+00:00
-- url     : https://prove2.me/theorems/037e3740-463e-4752-aa10-1bec95060f16
-- title:
--   Auto: aux main Twisted weighted tsum energy bound
-- statement:
--   The Auto construction uses the aux main Twisted weighted tsum energy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12247-L12282
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12247-L12282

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

theorem Auto.aux_mainTwisted_weighted_tsum_energy_bound {J : ℕ}
    (a : ℕ → Fin J → ℝ≥0∞) (v B : ℕ → ℝ≥0∞) (P U V : ℝ≥0∞)
    (hv0 : ∀ q, v q ≠ 0) (hvt : ∀ q, v q ≠ ∞)
    (henergy : ∀ q, ∑ j, (a q j) ^ 2 ≤ B q * P)
    (hU : (∑' q, (v q)⁻¹) ≤ U)
    (hV : (∑' q, v q * B q) ≤ V) :
    ∑ j, (∑' q, a q j) ^ 2 ≤ U * (V * P) := by sorry
