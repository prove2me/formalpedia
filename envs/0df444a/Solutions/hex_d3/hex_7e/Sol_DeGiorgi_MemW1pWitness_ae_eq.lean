-- Prove2me | solution 1 for DeGiorgi.MemW1pWitness.ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:43:46.712604+00:00
-- url     : https://prove2.me/submissions/6d50ef16-82f0-40d1-9e74-8358f46078be

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
namespace MemW1pWitness
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hw₁ hw₂ : MemW1pWitness 2 f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by
  let _ := (inferInstance : NeZero d)
  have hp2 : (1 : ENNReal) ≤ 2 := by
    norm_num
  have hcomp :
      ∀ i : Fin d,
        (fun x => hw₁.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hw₂.weakGrad x i) := by
    intro i
    exact HasWeakPartialDeriv.ae_eq hΩ (hw₁.isWeakGrad i) (hw₂.isWeakGrad i)
      ((hw₁.weakGrad_component_memLp i).locallyIntegrable hp2)
      ((hw₂.weakGrad_component_memLp i).locallyIntegrable hp2)
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  ext i
  exact hx i
end MemW1pWitness
end DeGiorgi
