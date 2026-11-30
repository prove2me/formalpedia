-- Prove2me | Theorems.hex_1d.hex_eb.Thm_Auto_aux_sd_integrable_shear_difference
-- name    : Auto.aux_sd_integrable_shear_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:32.255959+00:00
-- url     : https://prove2.me/theorems/1deb0fb8-8e5c-4bc9-9eab-435678235069
-- title:
--   Auto: aux sd integrable shear difference
-- statement:
--   The Auto construction uses the aux sd integrable shear difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L604-L638
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L604-L638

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

theorem Auto.aux_sd_integrable_shear_difference
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi) (t : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      psi z.2 * (f (z.1 - t * z.2) - f z.1)) := by sorry
