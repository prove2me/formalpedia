-- Prove2me | Theorems.hex_32.hex_66.Thm_Auto_aux_smoothing_G_reproduces
-- name    : Auto.aux_smoothing_G_reproduces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:46.327313+00:00
-- url     : https://prove2.me/theorems/3266ae4a-926d-465f-96a2-4b2651705537
-- title:
--   Auto: aux smoothing G reproduces
-- statement:
--   The Auto construction uses the aux smoothing G reproduces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1177-L1307
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1177-L1307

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

theorem Auto.aux_smoothing_G_reproduces (b : windowBasedBumpFunctions) :
    aux_realConvolution
      (fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun y ↦ b.phi0 y) x - b.phi0 x)
      (aux_realRescaled (1 / 4 : ℝ) (fun y ↦ b.phi0 y)) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun y ↦ b.phi0 y) x - b.phi0 x := by sorry
