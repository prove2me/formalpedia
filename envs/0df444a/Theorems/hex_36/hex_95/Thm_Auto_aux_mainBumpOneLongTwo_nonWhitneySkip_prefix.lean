-- Prove2me | Theorems.hex_36.hex_95.Thm_Auto_aux_mainBumpOneLongTwo_nonWhitneySkip_prefix
-- name    : Auto.aux_mainBumpOneLongTwo_nonWhitneySkip_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:42.358101+00:00
-- url     : https://prove2.me/theorems/3695fc5c-a739-5ed5-ab3f-eca41c42dba0
-- title:
--   Auto: aux main Bump One Long Two non Whitney Skip prefix
-- statement:
--   The Auto construction uses the aux main Bump One Long Two non Whitney Skip prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2432-L2551
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2432-L2551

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

theorem Auto.aux_mainBumpOneLongTwo_nonWhitneySkip_prefix {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (N : ℕ) (hN : 0 < N) :
    ∑ j : Fin N,
      eLpNorm
        (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
        ENNReal.ofReal ((N : ℝ) ^ variationExponent n) := by sorry
