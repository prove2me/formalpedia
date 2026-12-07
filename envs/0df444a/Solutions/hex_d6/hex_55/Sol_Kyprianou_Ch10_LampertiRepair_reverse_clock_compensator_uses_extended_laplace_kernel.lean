-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_clock_compensator_uses_extended_laplace_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:26:02.413587+00:00
-- url     : https://prove2.me/submissions/101b1379-6d03-4569-a2ee-8e212dca8503

import Theorems.hex_45.hex_43.Thm_Kyprianou_Ch10_LampertiRepair_true_reverse_clock_interior_hits_positive_finite_band
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false


theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (q a : Time) (k : ℝ) :
    let E (s : ℝ) := Y (min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)) (b : Mass)).toNNReal w
    let L := (min (a : Mass) (Clock.occupation Y w b)).toReal
    (∫ s in Ioc 0 L, k * Real.exp (-((q : ℝ) * (E s).toReal))) =
      k * ∫ s in Ioc 0 L, (expNegMass q (E s)).toReal := by
  dsimp only
  rw [← integral_const_mul]
  let L := min (a : Mass) (Clock.occupation Y w b)
  have hL : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hsL : ENNReal.ofReal s < L := by
    rw [← ENNReal.ofReal_toReal hL]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hs.2,hs.1.trans hs.2⟩
  have hsC : ENNReal.ofReal s < Clock.occupation Y w b := hsL.trans_le (min_le_right _ _)
  have he := Kyprianou.Ch10.LampertiRepair.true_reverse_clock_interior_hits_positive_finite_band Y w clip b hclip hi δ hδ hpos hAgree s hs.1 hsC
  let t := (min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)) (b : Mass)).toNNReal
  have hfin : Y t w ≠ ⊤ := he.2.2.symm ▸ ENNReal.coe_ne_top
  change k * Real.exp (-((q : ℝ) * (Y t w).toReal)) = k * (expNegMass q (Y t w)).toReal
  rw [expNegMass, if_neg hfin, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
