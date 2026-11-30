-- Prove2me | Theorems.hex_48.hex_b1.Thm_Auto_aux_leftBumpOneShort_prism_scaleK_eq_tensor
-- name    : Auto.aux_leftBumpOneShort_prism_scaleK_eq_tensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:59.292138+00:00
-- url     : https://prove2.me/theorems/48b1c37d-b7d1-51b3-97e4-b72edaaea313
-- title:
--   Auto: aux left Bump One Short prism scale K eq tensor
-- statement:
--   The Auto construction uses the aux left Bump One Short prism scale K eq tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4932-L4951
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4932-L4951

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

theorem Auto.aux_leftBumpOneShort_prism_scaleK_eq_tensor
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (t : ℝ) (ht : 0 < t)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ) :
    prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
      (aux_leftBumpOneShort_scaleK s psi t) (fun i x => F i x) =
      t⁻¹ * prismForm (d + 1) 1 (by omega) (by omega)
        (fun y : RealVector 1 × RealVector 1 =>
          aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.1 0) *
            aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.2 0))
        (fun i x => F i x) := by sorry
