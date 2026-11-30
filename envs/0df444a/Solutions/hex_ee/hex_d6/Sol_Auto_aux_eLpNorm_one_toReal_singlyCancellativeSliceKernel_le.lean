-- Prove2me | solution 1 for Auto.aux_eLpNorm_one_toReal_singlyCancellativeSliceKernel_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:45:31.952185+00:00
-- url     : https://prove2.me/submissions/2ee5e19c-c020-4e15-9af9-efc399b4620e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_03.hex_20.Thm_Auto_aux_eLpNorm_one_singlyCancellativeSliceKernel_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel k) (hrho : MemW0 rho) :
    (eLpNorm (aux_singlyCancellativeSliceKernel k rho) 1 volume).toReal ≤
      (eLpNorm rho 1 volume).toReal := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  apply ENNReal.toReal_mono
  · exact (memLp_one_iff_integrable.mpr
      (aux_memW0_integrable_of_addHaar hrho)).eLpNorm_ne_top
  · exact aux_eLpNorm_one_singlyCancellativeSliceKernel_le k rho hrho
end Auto
