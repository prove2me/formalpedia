-- Prove2me | solution 1 for Auto.aux_memW0_tensorSquareExtensionSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:48:25.042135+00:00
-- url     : https://prove2.me/submissions/2556d61a-7e38-420d-860c-f608f254a1fe

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_08.hex_34.Thm_Auto_aux_tensorSquareExtensionEquiv_apply
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (i : Fin (d + 1))
    (tildeM : MKernel d) (htildeM : MemW0 tildeM) (phi : ℝ → ℝ)
    (hphi : MemW0 phi) :
    MemW0 (fun y : RealVector (d + 1) × RealVector (d + 1) =>
      tildeM (eraseVector i y.1, eraseVector i y.2) * tensorSquare phi (y.1 i, y.2 i)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (d + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d × RealVector d)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector d × RealVector d) × (ℝ × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector (d + 1) × RealVector (d + 1))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hPhi2 : MemW0 (tensorSquare phi) := aux_memW0_tensorSquare phi hphi
  let H : ((RealVector d × RealVector d) × (ℝ × ℝ)) → ℝ :=
    fun p => tildeM p.1 * tensorSquare phi p.2
  have hH : MemW0 H := by
    simpa [H] using htildeM.aux_mul_prod hPhi2
  have hPullback : MemW0 (H ∘ aux_tensorSquareExtensionEquiv d i) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_tensorSquareExtensionEquiv d i)
  simpa [H, Function.comp_def, aux_tensorSquareExtensionEquiv_apply] using hPullback
end Auto
