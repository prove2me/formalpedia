-- Prove2me | Theorems.hex_38.hex_b3.Thm_Auto_aux_leftBumpOne_shortLong_finish_of_local
-- name    : Auto.aux_leftBumpOne_shortLong_finish_of_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:57.272989+00:00
-- url     : https://prove2.me/theorems/38b3a3a1-b39c-5abd-9fdd-27f7b0d1565b
-- title:
--   Auto: aux left Bump One short Long finish of local
-- statement:
--   The Auto construction uses the aux left Bump One short Long finish of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10801-L10867
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10801-L10867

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

theorem Auto.aux_leftBumpOne_shortLong_finish_of_local {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (B A : ℝ)
    (hBnonneg : 0 ≤ B) (hAnonneg : 0 ≤ A)
    (hA : aux_dyadicVariationBound A (fun x ↦ phi x) f.1)
    (hlocal : ∀ (J : ℕ), 0 < J → ∀ κ : Finset ℤ, κ.card ≤ J + 1 →
      ∑ k ∈ κ,
        (finiteVariationSeminorm
          (fun s : aux_dyadicInterval k ↦
            aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) :
    aux_variationBound (8 * B + 2 * A) (fun x ↦ phi x) f.1 := by sorry
