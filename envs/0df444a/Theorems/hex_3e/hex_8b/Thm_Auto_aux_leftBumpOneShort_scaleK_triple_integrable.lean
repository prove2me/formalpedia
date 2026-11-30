-- Prove2me | Theorems.hex_3e.hex_8b.Thm_Auto_aux_leftBumpOneShort_scaleK_triple_integrable
-- name    : Auto.aux_leftBumpOneShort_scaleK_triple_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:43.706165+00:00
-- url     : https://prove2.me/theorems/3e8b085d-8f28-5b17-8887-7b3550868fb2
-- title:
--   Auto: aux left Bump One Short scale K triple integrable
-- statement:
--   The Auto construction uses the aux left Bump One Short scale K triple integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5017-L5064
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5017-L5064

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

theorem Auto.aux_leftBumpOneShort_scaleK_triple_integrable
    (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) :
    Integrable (fun q : ℝ × (RealVector 1 × ℝ) =>
      aux_leftBumpOneShort_scaleK s psi q.1 q.2)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by sorry
