-- Prove2me | Theorems.hex_38.hex_b3.Thm_Auto_aux_normASum_eLpNorm_two_toReal_eq_sqrt_integral_sq
-- name    : Auto.aux_normASum_eLpNorm_two_toReal_eq_sqrt_integral_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:02.558348+00:00
-- url     : https://prove2.me/theorems/38b35f45-7521-56ce-b8bd-543e4a3f3f84
-- title:
--   Auto: aux norm ASum e Lp Norm two to Real eq sqrt integral sq
-- statement:
--   The Auto construction uses the aux norm ASum e Lp Norm two to Real eq sqrt integral sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L371-L378
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L371-L378

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_normASum_eLpNorm_two_toReal_eq_sqrt_integral_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by sorry
