-- Prove2me | Theorems.hex_11.hex_d3.Thm_Auto_aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le
-- name    : Auto.aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:14.288031+00:00
-- url     : https://prove2.me/theorems/11d3b9e7-025e-4c60-8c4b-66e92f2ec9b3
-- title:
--   Auto: aux main Bump One Long Two non Whitney Skip prefix le
-- statement:
--   The Auto construction uses the aux main Bump One Long Two non Whitney Skip prefix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2553-L2576
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2553-L2576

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

theorem Auto.aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (N J : ℕ) (hNJ : N ≤ J) :
    ∑ j : Fin N,
      eLpNorm
        (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
