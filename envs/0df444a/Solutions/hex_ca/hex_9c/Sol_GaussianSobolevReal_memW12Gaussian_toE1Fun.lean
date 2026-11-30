-- Prove2me | solution 1 for GaussianSobolevReal.memW12Gaussian_toE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:40.268834+00:00
-- url     : https://prove2.me/submissions/3de44741-6c15-4bc9-ae70-e988e1fcbb37

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_b6.hex_90.Thm_GaussianSobolevReal_measurableEquivE1Real_symm_eq
import Theorems.hex_bd.hex_37.Thm_GaussianSobolevReal_stdGaussianE_1_eq_map_gaussianReal
import Theorems.hex_8d.hex_79.Thm_GaussianSobolevReal_fderiv_toE1Fun

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (hf : MemW12GaussianReal f (gaussianReal 0 1))
    (hf_diff : Differentiable ℝ f) :
    GaussianSobolev.MemW12Gaussian 1 (toE1Fun f) (stdGaussianE 1) := by
  -- MemW12Gaussian means: MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ
  constructor
  · rw [stdGaussianE_1_eq_map_gaussianReal]
    rw [← measurableEquivE1Real_symm_eq]
    rw [MeasurableEquiv.memLp_map_measure_iff measurableEquivE1Real.symm]
    have heq : toE1Fun f ∘ measurableEquivE1Real.symm = f := by
      ext x
      simp only [toE1Fun, Function.comp_apply, measurableEquivE1Real_symm_eq, Equiv.apply_symm_apply]
    rw [heq]
    exact hf.1
  · -- fderiv of toE1Fun f ∈ Lp²(stdGaussianE 1)
    rw [stdGaussianE_1_eq_map_gaussianReal]
    rw [← measurableEquivE1Real_symm_eq]
    rw [MeasurableEquiv.memLp_map_measure_iff measurableEquivE1Real.symm]
    -- Show the fderiv on E 1 composed with equiv.symm relates to fderiv on ℝ
    have heq : (fun x => fderiv ℝ (toE1Fun f) x) ∘ measurableEquivE1Real.symm =
        fun y => (fderiv ℝ f y).comp (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ) := by
      ext y
      simp only [Function.comp_apply, measurableEquivE1Real_symm_eq]
      rw [fderiv_toE1Fun f hf_diff]
      simp only [Equiv.apply_symm_apply]
    rw [heq]
    -- Now show that x ↦ (fderiv ℝ f x).comp iso has the same Lp norm as fderiv ℝ f
    -- Use: ‖L.comp iso‖ = ‖L‖ for isometries
    have hiso_eq : (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ) =
        linearIsometryEquivE1Real.toLinearIsometry.toContinuousLinearMap := rfl
    have hnorm_eq : ∀ y, ‖(fderiv ℝ f y).comp (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ)‖ =
        ‖fderiv ℝ f y‖ := by
      intro y
      rw [hiso_eq]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
        (fderiv ℝ f y) linearIsometryEquivE1Real
    -- Use MemLp.of_le: MemLp g p μ → AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) → MemLp f p μ
    apply MemLp.of_le hf.2
    · -- AEStronglyMeasurable: (fderiv ℝ f ·).comp iso is measurable
      -- The map L ↦ L.comp iso is a continuous linear map (apply compSL.flip to iso)
      let iso := (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ)
      -- compSL.flip iso : (ℝ →L[ℝ] ℝ) →L[ℝ] (E 1 →L[ℝ] ℝ) maps L to L.comp iso
      let compWithIso : (ℝ →L[ℝ] ℝ) →L[ℝ] (GaussianSobolev.E 1 →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compSL (GaussianSobolev.E 1) ℝ ℝ (RingHom.id ℝ) (RingHom.id ℝ)).flip iso
      exact compWithIso.continuous.comp_aestronglyMeasurable hf.2.aestronglyMeasurable
    · filter_upwards with x
      rw [hnorm_eq]
end GaussianSobolevReal
