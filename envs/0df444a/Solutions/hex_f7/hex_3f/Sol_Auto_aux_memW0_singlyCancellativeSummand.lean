-- Prove2me | solution 1 for Auto.aux_memW0_singlyCancellativeSummand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:33:57.966129+00:00
-- url     : https://prove2.me/submissions/7d24b5fd-d335-4a3d-bcfb-799ddc81f332

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun u : RealVector k × ℝ =>
      ∫ q : ℝ, rho (u.1, u.2 - q) * phi q) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let G : ((RealVector k × ℝ) × ℝ) → ℝ := fun uq => rho uq.1 * phi uq.2
  have hG : MemW0 G := by
    simpa [G] using hrho.aux_mul_prod hphi
  have hGs : MemW0 (G ∘ aux_singlyCancellativeShear k) :=
    aux_memW0_comp_continuousLinearEquiv hG (aux_singlyCancellativeShear k)
  have hI := aux_memW0_integral_slice_of_addHaar hGs
  simpa [G, aux_singlyCancellativeShear, Function.comp_def] using hI
end Auto
