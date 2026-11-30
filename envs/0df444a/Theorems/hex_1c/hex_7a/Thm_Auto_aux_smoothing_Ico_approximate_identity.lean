-- Prove2me | Theorems.hex_1c.hex_7a.Thm_Auto_aux_smoothing_Ico_approximate_identity
-- name    : Auto.aux_smoothing_Ico_approximate_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:43.615132+00:00
-- url     : https://prove2.me/theorems/1c7a15e5-72c2-450a-ae7f-b8d8b61bba89
-- title:
--   Auto: aux smoothing Ico approximate identity
-- statement:
--   The Auto construction uses the aux smoothing Ico approximate identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1770-L1789
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1770-L1789

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_Ico_approximate_identity (b : windowBasedBumpFunctions) :
    Tendsto (fun N : ℕ => eLpNorm (fun x : ℝ =>
      aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_smoothing_R b (-(N : ℤ))) x - aux_indicator (Set.Icc 0 1) x) 2 volume)
      atTop (nhds 0) := by sorry
