-- Prove2me | solution 1 for Auto.aux_memW0_singlyCancellativeExpandedKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:34:00.863283+00:00
-- url     : https://prove2.me/submissions/7b126d77-ac96-4e67-8672-25adc3d9035c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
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
    MemW0 (aux_singlyCancellativeExpandedKernel k rho phi) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let G : ((RealVector k × ℝ) × ℝ) → ℝ := fun p => rho p.1 * phi p.2
  have hG : MemW0 G := by
    simpa [G] using hrho.aux_mul_prod hphi
  have hGs : MemW0 (G ∘ aux_singlyCancellativeShear k) :=
    aux_memW0_comp_continuousLinearEquiv hG (aux_singlyCancellativeShear k)
  have hEq : aux_singlyCancellativeExpandedKernel k rho phi =
      G ∘ aux_singlyCancellativeShear k := by
    funext p
    rcases p with ⟨u, q⟩
    simp [aux_singlyCancellativeExpandedKernel, G, aux_singlyCancellativeShear]
  rw [hEq]
  exact hGs
end Auto
