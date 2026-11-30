-- Prove2me | solution 1 for Auto.aux_diagonalDerivative_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:32.316806+00:00
-- url     : https://prove2.me/submissions/ea3530bc-6021-4718-b7ec-f051d0fadb92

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
namespace Auto
theorem _root_.solution {f : ℝ → ℝ} {v : RealPlane}
    (hf₀ : DifferentiableAt ℝ f v.1) (hf₁ : DifferentiableAt ℝ f v.2) :
    aux_diagonalDerivative (fun w : RealPlane => f w.1 * f w.2) v =
      deriv f v.1 * f v.2 + f v.1 * deriv f v.2 := by
  have harg₀base :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := v.1)).add (hasDerivAt_id (x := (0 : ℝ)))
  have harg₀ : HasDerivAt (fun t : ℝ => v.1 + t) 1 0 := by
    have heq : (fun t : ℝ => v.1 + t) =ᶠ[nhds 0]
        ((fun _ : ℝ => v.1) + id) := by
      filter_upwards [] with t
      rfl
    have harg₀' : HasDerivAt (fun t : ℝ => v.1 + t) (0 + 1) 0 :=
      harg₀base.congr_of_eventuallyEq heq
    simpa using harg₀'
  have harg₁base :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := v.2)).add (hasDerivAt_id (x := (0 : ℝ)))
  have harg₁ : HasDerivAt (fun t : ℝ => v.2 + t) 1 0 := by
    have heq : (fun t : ℝ => v.2 + t) =ᶠ[nhds 0]
        ((fun _ : ℝ => v.2) + id) := by
      filter_upwards [] with t
      rfl
    have harg₁' : HasDerivAt (fun t : ℝ => v.2 + t) (0 + 1) 0 :=
      harg₁base.congr_of_eventuallyEq heq
    simpa using harg₁'
  have hleft : HasDerivAt (fun t : ℝ => f (v.1 + t)) (deriv f v.1) 0 := by
    have hf₀' : HasDerivAt f (deriv f v.1) (v.1 + 0) := by
      simpa using hf₀.hasDerivAt
    have hleft₀ := hf₀'.comp 0 harg₀
    have heq : (fun t : ℝ => f (v.1 + t)) =ᶠ[nhds 0]
        (f ∘ fun t : ℝ => v.1 + t) := by
      filter_upwards [] with t
      rfl
    have hleft₁ : HasDerivAt (fun t : ℝ => f (v.1 + t)) (deriv f v.1 * 1) 0 :=
      hleft₀.congr_of_eventuallyEq heq
    simpa using hleft₁
  have hright : HasDerivAt (fun t : ℝ => f (v.2 + t)) (deriv f v.2) 0 := by
    have hf₁' : HasDerivAt f (deriv f v.2) (v.2 + 0) := by
      simpa using hf₁.hasDerivAt
    have hright₀ := hf₁'.comp 0 harg₁
    have heq : (fun t : ℝ => f (v.2 + t)) =ᶠ[nhds 0]
        (f ∘ fun t : ℝ => v.2 + t) := by
      filter_upwards [] with t
      rfl
    have hright₁ : HasDerivAt (fun t : ℝ => f (v.2 + t)) (deriv f v.2 * 1) 0 :=
      hright₀.congr_of_eventuallyEq heq
    simpa using hright₁
  have hprod := hleft.mul hright
  have hprod' : HasDerivAt (fun t : ℝ => f (v.1 + t) * f (v.2 + t))
      (deriv f v.1 * f v.2 + f v.1 * deriv f v.2) 0 := by
    have heq : (fun t : ℝ => f (v.1 + t) * f (v.2 + t)) =ᶠ[nhds 0]
        ((fun t : ℝ => f (v.1 + t)) * (fun t : ℝ => f (v.2 + t))) := by
      filter_upwards [] with t
      rfl
    have hprod₁ := hprod.congr_of_eventuallyEq heq
    simpa using hprod₁
  unfold aux_diagonalDerivative
  simpa using hprod'.deriv
end Auto
