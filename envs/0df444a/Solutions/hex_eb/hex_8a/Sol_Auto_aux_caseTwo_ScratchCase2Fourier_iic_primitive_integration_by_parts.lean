-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.iic_primitive_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:02.794581+00:00
-- url     : https://prove2.me/submissions/fb848459-b40e-42ab-b4dc-0ced6b8655ca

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
    (hrhoInt : Integrable rho) (hg : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hprimeg : Integrable (fun x : ℝ => rho x * g x))
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in Set.Iic x, rho q) * fderiv ℝ g x 1))
    (hprimitive : Integrable (fun x : ℝ => (∫ q : ℝ in Set.Iic x, rho q) * g x)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in Set.Iic x, rho q) * fderiv ℝ g x 1 := by
  let P : ℝ → ℝ := fun x => ∫ q : ℝ in Set.Iic x, rho q
  let R : ℝ → ℝ := fun x => ∫ q : ℝ in (0 : ℝ)..x, rho q
  have hP_eq (x : ℝ) : P x = P 0 + R x := by
    have h := intervalIntegral.integral_Iic_sub_Iic (f := rho)
      (a := (0 : ℝ)) (b := x) hrhoInt.integrableOn hrhoInt.integrableOn
    dsimp [P, R]
    linarith
  have hPfun : P = fun x : ℝ => P 0 + R x := by
    funext x
    exact hP_eq x
  have hRderiv (x : ℝ) : HasDerivAt R (rho x) x := by
    exact (hrho.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hPderiv (x : ℝ) : HasDerivAt P (rho x) x := by
    have hsum := (hasDerivAt_const (x := x) (c := P 0)).add (hRderiv x)
    have heq : P =ᶠ[nhds x] ((fun _ : ℝ => P 0) + R) := by
      filter_upwards [] with y
      exact hP_eq y
    have hmain := hsum.congr_of_eventuallyEq heq
    simpa using hmain
  have hPdiff (x : ℝ) : DifferentiableAt ℝ P x := (hPderiv x).differentiableAt
  have hfderiv (x : ℝ) : fderiv ℝ P x 1 = rho x := by
    rw [(hPderiv x).hasFDerivAt.fderiv]
    simp
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := P) (g := g) (v := (1 : ℝ))
    (by simpa [hfderiv] using hprimeg)
    (by simpa [P] using hprimitiveDeriv)
    (by simpa [P] using hprimitive)
    (fun x _ => hPdiff x)
    (fun x _ => hg x)
  have hparts' :
      (∫ x : ℝ, P x * fderiv ℝ g x 1) = -∫ x : ℝ, rho x * g x := by
    simpa [hfderiv] using hparts
  change (∫ x : ℝ, rho x * g x) = -∫ x : ℝ, P x * fderiv ℝ g x 1
  rw [hparts']
  ring
end Auto.aux_caseTwo.ScratchCase2Fourier
