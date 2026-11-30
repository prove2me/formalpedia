-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.primitive_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:26.419786+00:00
-- url     : https://prove2.me/submissions/8c5a285b-1a89-48e8-bdf8-e1bd6ef70cde

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (rho g : ℝ → ℝ) (hrho : Continuous rho)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hprimeg : Integrable (fun x : ℝ => rho x * g x))
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1))
    (hprimitive : Integrable (fun x : ℝ => (∫ q : ℝ in (0 : ℝ)..x, rho q) * g x)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1 := by
  let R : ℝ → ℝ := fun x => ∫ q : ℝ in (0 : ℝ)..x, rho q
  have hRderiv (x : ℝ) : HasDerivAt R (rho x) x := by
    exact (hrho.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hRdiff (x : ℝ) : DifferentiableAt ℝ R x := (hRderiv x).differentiableAt
  have hfderiv (x : ℝ) : fderiv ℝ R x 1 = rho x := by
    rw [(hRderiv x).hasFDerivAt.fderiv]
    simp
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := R) (g := g) (v := (1 : ℝ))
    (by simpa [hfderiv] using hprimeg)
    (by simpa [R] using hprimitiveDeriv)
    (by simpa [R] using hprimitive)
    (fun x _ => hRdiff x)
    (fun x _ => hg x)
  have hparts' :
      (∫ x : ℝ, R x * fderiv ℝ g x 1) = -∫ x : ℝ, rho x * g x := by
    simpa [hfderiv] using hparts
  change (∫ x : ℝ, rho x * g x) = -∫ x : ℝ, R x * fderiv ℝ g x 1
  rw [hparts']
  ring
end Auto.aux_caseTwo.ScratchCase2Fourier
