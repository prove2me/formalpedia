-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reciprocal_double_clock_recovers_physical_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:22:51.718066+00:00
-- url     : https://prove2.me/submissions/f766ef63-8e6e-445b-9ac0-3e816c578d05

import Theorems.hex_ee.hex_b1.Thm_Kyprianou_Ch10_LampertiRepair_inverse_strictly_before_cutoff_iff_level_below_occupation
import Theorems.hex_aa.hex_22.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_inverse_pushes_lebesgue_to_weighted_time
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (X : Time → ℝ) (hX : Measurable X) (b : Time)
    (hb : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤) :
    let A := Clock.reciprocal (fun t (_ : Unit) => X t) ()
    let Y (u : Time) (_ : Unit) :=
      ENNReal.ofReal (X (Clock.inverse A (u : Mass)).toNNReal)
    Clock.occupation Y () (A b).toNNReal = (b : Mass) := by
  let W (t : Time) (_ : Unit) := Clock.positiveReciprocal (X t)
  let A := Clock.occupation W ()
  let D (r : ℝ) := W r.toNNReal ()
  let g (s : ℝ) := (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toReal
  let f (r : ℝ) := ENNReal.ofReal (X r.toNNReal)
  let U := Ioc (0 : ℝ) (b : ℝ)
  let V := Ioc (0 : ℝ) (A b).toReal
  let vol : Measure ℝ := volume
  have hh : A b ≠ ⊤ := hb
  have hD : Measurable D := by
    have H := hX.comp measurable_real_toNNReal
    exact Measurable.ite (measurableSet_lt measurable_const H)
      (ENNReal.measurable_ofReal.comp H.inv) measurable_const
  have hof : Measurable f := ENNReal.measurable_ofReal.comp (hX.comp measurable_real_toNNReal)
  have hFin : (∫⁻ r in U, D r ∂vol) ≠ ⊤ := by
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := vol))]
    exact hh
  have hAe : ∀ᵐ r ∂vol.restrict U, D r < ⊤ := ae_lt_top' hD.aemeasurable hFin
  have hg : Measurable g := by
    have H : Monotone (Clock.inverse A) := fun _ _ hst =>
      sInf_le_sInf (fun _ hz => ⟨hz.1,hst.trans_lt hz.2⟩)
    exact ENNReal.measurable_toReal.comp
      ((H.measurable.comp ENNReal.measurable_ofReal).min measurable_const)
  have hEq : (vol.restrict V).map g = (vol.withDensity D).restrict U := Kyprianou.Ch10.LampertiRepair.finite_occupation_inverse_pushes_lebesgue_to_weighted_time W b hh
  have hI : (∫⁻ s in V, f (g s) ∂vol) = (b : Mass) := by
    rw [← lintegral_map hof hg, hEq, restrict_withDensity measurableSet_Ioc,
      lintegral_withDensity_eq_lintegral_mul _ hD hof]
    have hOne : (fun r => D r * f r) =ᵐ[vol.restrict U] fun _ => (1 : Mass) := by
      filter_upwards [hAe] with r hr
      have hp : 0 < X r.toNNReal := by
        by_contra! h
        simpa [D,W,Clock.positiveReciprocal,not_lt_of_ge h] using hr
      simp only [D,W,Clock.positiveReciprocal,hp,if_true,f,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]
    change (∫⁻ r in U, D r * f r ∂vol) = (b : Mass)
    rw [lintegral_congr_ae hOne,lintegral_const, Measure.restrict_apply_univ,one_mul,Real.volume_Ioc,
      sub_zero,ENNReal.ofReal_coe_nnreal]
  let Y (u : Time) (_ : Unit) := ENNReal.ofReal (X (Clock.inverse A (u : Mass)).toNNReal)
  change Clock.occupation Y () (A b).toNNReal = _
  unfold Clock.occupation
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
  change (∫⁻ s in Ioo (0 : ℝ) (A b).toReal, Y s.toNNReal ()) = _
  rw [← hI,show vol.restrict V = volume.restrict (Ioo (0 : ℝ) (A b).toReal) from
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hSmall : ENNReal.ofReal s < A b := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hb).mp
    (by rw [ENNReal.toReal_ofReal hs.1.le]; exact hs.2)
  have hi : Clock.inverse A (ENNReal.ofReal s) < (b : Mass) := (Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation W _ b).mpr hSmall
  simp only [Y,g,f,ENNReal.ofNNReal_toNNReal,ENNReal.toNNReal_toReal_eq,min_eq_left hi.le]
