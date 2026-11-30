-- Prove2me | Theorems.hex_19.hex_e9.Thm_Auto_reduction_scale_conditions
-- name    : Auto.reduction_scale_conditions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:25:41.331722+00:00
-- url     : https://prove2.me/theorems/19e94670-0a69-59e3-92d4-71ff79159765
-- title:
--   Auto: reduction scale conditions
-- statement:
--   The Auto construction uses the reduction scale conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L324-L357
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L324-L357

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.reduction_scale_conditions (D : ReductionData) (h : ℕ) (j : ℤ) :
    0 < rhoLowerScale D.a h j ∧ 0 < rhoUpperScale D.a h j ∧
      2 * ((2 : ℝ) ^ h * D.a (j - 1)) ≤ 2 * rhoLowerScale D.a h j ∧
      2 * rhoLowerScale D.a h j ≤ rhoUpperScale D.a h j ∧
      rhoUpperScale D.a h j ≤ (2 : ℝ) ^ h * D.a j := by sorry
