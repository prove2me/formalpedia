-- Prove2me | solution 1 for Auto.aux_monotonicityKernel_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:26:11.338573+00:00
-- url     : https://prove2.me/submissions/dcccce57-b81e-44ba-bdc2-c8ea0ba8d283

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_c0.hex_11.Thm_Auto_aux_memW0_positivityExpandedKernel
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar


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
    (rho rhotilde : KKernel k) (hrho : MemW0 rho) (hrhotilde : MemW0 rhotilde)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    (fun u => monotonicityKernel k rhotilde phi u - monotonicityKernel k rho phi u) =
      monotonicityKernel k (fun x => rhotilde x - rho x) phi := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (((RealVector k × ℝ) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector (k + 1) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have htildeW := aux_memW0_positivityExpandedKernel k rhotilde hrhotilde phi hphi
    (Fin.last k)
  have hrhoW := aux_memW0_positivityExpandedKernel k rho hrho phi hphi (Fin.last k)
  have htildeI (u : RealVector (k + 1) × ℝ) :
      Integrable (fun q : ℝ =>
        aux_positivityExpandedKernel k rhotilde phi (Fin.last k) (u, q)) :=
    aux_memW0_integrable_of_addHaar (htildeW.aux_memW0_slice_of_addHaar u)
  have hrhoI (u : RealVector (k + 1) × ℝ) :
      Integrable (fun q : ℝ =>
        aux_positivityExpandedKernel k rho phi (Fin.last k) (u, q)) :=
    aux_memW0_integrable_of_addHaar (hrhoW.aux_memW0_slice_of_addHaar u)
  funext u
  change (∫ q : ℝ,
      rhotilde (eraseVector (Fin.last k) u.1, u.2 - q) * phi (u.1 (Fin.last k) + q) * phi q) -
      (∫ q : ℝ,
        rho (eraseVector (Fin.last k) u.1, u.2 - q) * phi (u.1 (Fin.last k) + q) * phi q) =
      ∫ q : ℝ,
        (rhotilde (eraseVector (Fin.last k) u.1, u.2 - q) -
          rho (eraseVector (Fin.last k) u.1, u.2 - q)) * phi (u.1 (Fin.last k) + q) * phi q
  rw [← integral_sub]
  · apply integral_congr_ae
    filter_upwards [] with q
    ring
  · simpa [aux_positivityExpandedKernel] using htildeI u
  · simpa [aux_positivityExpandedKernel] using hrhoI u
end Auto
