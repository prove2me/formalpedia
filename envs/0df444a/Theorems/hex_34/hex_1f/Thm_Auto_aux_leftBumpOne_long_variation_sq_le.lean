-- Prove2me | Theorems.hex_34.hex_1f.Thm_Auto_aux_leftBumpOne_long_variation_sq_le
-- name    : Auto.aux_leftBumpOne_long_variation_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:52.482162+00:00
-- url     : https://prove2.me/theorems/341fcb35-1844-5bed-8494-78c6f9571970
-- title:
--   Auto: aux left Bump One long variation sq le
-- statement:
--   The Auto construction uses the aux left Bump One long variation sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10708-L10799
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10708-L10799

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

theorem Auto.aux_leftBumpOne_long_variation_sq_le {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (J : ℕ) (_hJ : 0 < J)
    (A : ℝ) (hA : aux_dyadicVariationBound A (fun x ↦ phi x) f.1) :
    (finiteVariationSeminorm
      (fun s : Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k) ↦
        aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
