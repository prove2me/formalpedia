-- Prove2me | solution 1 for Auto.mToK_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:56:42.847731+00:00
-- url     : https://prove2.me/submissions/a702a3c2-2f49-4859-8248-b61f76b5fd22

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) (M : MKernel k)
    (hM : MemW0 M) : MemW0 (mToK k hk M) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k - 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k - 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × RealVector k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × RealVector (k - 1))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let G : ((RealVector k × ℝ) × RealVector (k - 1)) → ℝ :=
    M ∘ aux_mToKContinuousLinearEquiv k hk
  have hG : MemW0 G := aux_memW0_comp_continuousLinearEquiv hM
    (aux_mToKContinuousLinearEquiv k hk)
  have hI := aux_memW0_integral_slice_of_addHaar hG
  change MemW0 (fun z : RealVector k × ℝ =>
    ∫ p : RealVector (k - 1), M (mToKPoint k hk z p)) at hI
  exact hI
end Auto
