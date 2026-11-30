-- Prove2me | solution 1 for Auto.aux_twoBump_integral_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:47.017714+00:00
-- url     : https://prove2.me/submissions/1e3a318b-ba8e-42dc-b31f-9b9de9e23d93

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {f g h : ℝ → ℝ} {K w : ℝ}
    (hg : Integrable g) (hh : Integrable h) (hfn : ∀ x, 0 ≤ f x)
    (hpoint : ∀ x, f x ≤ K * w * (g x + h x)) :
    ∫ x : ℝ, f x ≤ K * w * ((∫ x : ℝ, g x) + ∫ x : ℝ, h x) := by
  have hright : Integrable (fun x : ℝ => K * w * (g x + h x)) :=
    (hg.add hh).const_mul (K * w)
  calc
    ∫ x : ℝ, f x ≤ ∫ x : ℝ, K * w * (g x + h x) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall hfn) hright
        (Filter.Eventually.of_forall hpoint)
    _ = K * w * ((∫ x : ℝ, g x) + ∫ x : ℝ, h x) := by
      rw [integral_const_mul, integral_add hg hh]
end Auto
