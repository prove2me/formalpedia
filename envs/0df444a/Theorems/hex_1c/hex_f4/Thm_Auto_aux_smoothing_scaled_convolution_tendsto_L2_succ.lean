-- Prove2me | Theorems.hex_1c.hex_f4.Thm_Auto_aux_smoothing_scaled_convolution_tendsto_L2_succ
-- name    : Auto.aux_smoothing_scaled_convolution_tendsto_L2_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:07.135899+00:00
-- url     : https://prove2.me/theorems/1cf411d8-4688-46e7-a058-d1a95087a2fc
-- title:
--   Auto: aux smoothing scaled convolution tendsto L2 succ
-- statement:
--   The Auto construction uses the aux smoothing scaled convolution tendsto L2 succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1740-L1748
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1740-L1748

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

theorem Auto.aux_smoothing_scaled_convolution_tendsto_L2_succ (f psi : ℝ → ℝ)
    (hf : Integrable f) (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ y, |psi y| ≤ C) :
    Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution f (aux_realRescaled ((2 : ℝ) ^ ((N + 1 : ℕ) : ℤ)) psi))
      2 volume) atTop (nhds 0) := by sorry
