-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_integral_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:08:48.449864+00:00
-- url     : https://prove2.me/submissions/645df14c-da5f-4edb-be52-8b756eff256b

module
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
namespace UnitaryProducts
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {B : ℝ → ℝ} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → ‖deriv f t‖ ≤ B t)
    (hi : IntervalIntegrable B volume a b) :
    ‖f b - f a‖ ≤ ∫ t in a..b, B t := by
  have hae' : ∀ᵐ t ∂volume.restrict (uIoc a b), ‖deriv f t‖ ≤ B t := by
    rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    exact (hS.ae_notMem volume).mono fun t hn ht ↦ hb t ht hn
  rw [← integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab hS hc
    (fun t ht ↦ (hd t ht.1 ht.2).hasDerivAt)
    (hi.mono_fun (aestronglyMeasurable_deriv _ _) (hae'.mono fun t ht ↦ ht.trans (le_abs_self _)))]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ hi
  rwa [← ae_restrict_iff' measurableSet_Ioc, ← uIoc_of_le hab]
end UnitaryProducts
