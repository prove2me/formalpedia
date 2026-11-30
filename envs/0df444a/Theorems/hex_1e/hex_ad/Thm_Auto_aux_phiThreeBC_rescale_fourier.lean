-- Prove2me | Theorems.hex_1e.hex_ad.Thm_Auto_aux_phiThreeBC_rescale_fourier
-- name    : Auto.aux_phiThreeBC.rescale_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:01.202632+00:00
-- url     : https://prove2.me/theorems/1ead9e97-db9a-4db8-831e-a5c76c173d81
-- title:
--   aux phi Three BC: rescale fourier
-- statement:
--   The aux phi Three BC construction uses the rescale fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2495-L2531
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2495-L2531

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
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.rescale_fourier (t : ℝ) (ht : 0 < t)
    (f : ℝ → ℝ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_realRescaled t f x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (t * xi) := by sorry
