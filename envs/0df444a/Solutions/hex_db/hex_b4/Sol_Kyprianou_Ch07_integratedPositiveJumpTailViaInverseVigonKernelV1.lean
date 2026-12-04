-- Prove2me | solution 1 for Kyprianou.Ch07.integratedPositiveJumpTailViaInverseVigonKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:21:14.952663+00:00
-- url     : https://prove2.me/submissions/6cd00f52-6de6-499f-9c94-8cecc50c46ee

import Theorems.hex_b2.hex_71.Thm_AvramDividend_Classical_excursion_ladder_tail_tonelli_formula
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false


/-- A conditional inverse-Vigon tail law identifies the integrated truncated
height moment with the double kernel involving the half-open renewal band. -/
theorem solution
    (Pi PiH U : Measure ℝ) [SFinite Pi] [SFinite PiH] [SFinite U] (x : ℝ)
    (hV : ∀ u : ℝ, 0 < u →
      PiH (Ioi u) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (u + z)) ∂U) :
    (∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH) =
      ∫⁻ t : ℝ, (∫⁻ u : ℝ in Ioo 0 (min x t),
        U (Ico 0 (t-u)) ∂volume) ∂Pi := by
  let w : ℝ → ℝ≥0∞ := (Iio x).indicator (fun _ => 1)
  have hw : Measurable w := measurable_const.indicator measurableSet_Iio
  have hLeft (u : ℝ) :
      (Ioi (0 : ℝ)).indicator w u * (∫⁻ z in Ioi u, (1 : ℝ≥0∞) ∂PiH) =
        (Ioo (0 : ℝ) x).indicator (fun s => PiH (Ioi s)) u := by
    rw [setLIntegral_const, one_mul]
    by_cases hu : 0 < u <;> by_cases hux : u < x <;> simp [w, hu, hux]
  have hRight (h : ℝ) : (1 : ℝ≥0∞) * (∫⁻ u in Ioo 0 h, w u ∂volume) =
      ENNReal.ofReal (min x h) := by
    have hInter : Iio x ∩ Ioo (0 : ℝ) h = Ioo 0 (min x h) := by
      ext u
      simp [and_left_comm]
    rw [one_mul, show w = (Iio x).indicator (fun _ => 1) from rfl,
      setLIntegral_indicator measurableSet_Iio, hInter, setLIntegral_const, one_mul,
      Real.volume_Ioo, sub_zero]
  have hBase :=
    AvramDividend.Classical.excursion_ladder_tail_tonelli_formula
      PiH w (fun _ => 1) hw measurable_const
  have hArea :
      (∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH) =
      ∫⁻ u in Ioo 0 x, PiH (Ioi u) ∂volume := by
    calc
      _ = (∫⁻ h : ℝ, (1 : ℝ≥0∞) * (∫⁻ u in Ioo 0 h, w u ∂volume) ∂PiH) :=
        lintegral_congr (fun h => (hRight h).symm)
      _ = (∫⁻ u : ℝ, (Ioi (0 : ℝ)).indicator w u *
        (∫⁻ z in Ioi u, (1 : ℝ≥0∞) ∂PiH) ∂volume) := hBase.symm
      _ = (∫⁻ u : ℝ, (Ioo (0 : ℝ) x).indicator
          (fun s => PiH (Ioi s)) u ∂volume) := lintegral_congr hLeft
      _ = _ := lintegral_indicator measurableSet_Ioo _
  have hReorderTail (u : ℝ) :
      (∫⁻ z : ℝ in Ici 0, Pi (Ioi (u+z)) ∂U) =
        ∫⁻ t : ℝ, U (Ico 0 (t-u)) ∂Pi := by
    let F (z t : ℝ) : ℝ≥0∞ := if u + z < t then 1 else 0
    have hFm : Measurable (Function.uncurry F) := by
      change Measurable (fun p : ℝ × ℝ => if u + p.1 < p.2 then (1 : ℝ≥0∞) else 0)
      exact Measurable.ite (measurableSet_lt (measurable_const.add measurable_fst)
        measurable_snd) measurable_const measurable_const
    have hFz (z : ℝ) : (∫⁻ t : ℝ, F z t ∂Pi) = Pi (Ioi (u+z)) := by
      have hRep : F z = (Ioi (u+z)).indicator (fun _ => 1) := by
        funext t
        simp [F, indicator_apply]
      rw [hRep, lintegral_indicator_const measurableSet_Ioi, one_mul]
    have hFt (t : ℝ) : (∫⁻ z : ℝ in Ici 0, F z t ∂U) = U (Ico 0 (t-u)) := by
      have hRep : (fun z => F z t) = (Iio (t-u)).indicator (fun _ => 1) := by
        funext z
        have h : z < t-u ↔ u+z < t := by rw [lt_sub_iff_add_lt, add_comm z u]
        simp [F, indicator_apply, h]
      have hInter : Iio (t-u) ∩ Ici 0 = Ico 0 (t-u) := by
        ext z
        simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_Ico, and_comm]
      rw [hRep, lintegral_indicator_const measurableSet_Iio, one_mul,
        Measure.restrict_apply measurableSet_Iio, hInter]
    calc
      _ = (∫⁻ z : ℝ in Ici 0, (∫⁻ t : ℝ, F z t ∂Pi) ∂U) :=
        lintegral_congr (fun z => (hFz z).symm)
      _ = (∫⁻ t : ℝ, (∫⁻ z : ℝ in Ici 0, F z t ∂U) ∂Pi) :=
        lintegral_lintegral_swap (μ := U.restrict (Ici 0)) (ν := Pi) hFm.aemeasurable
      _ = _ := lintegral_congr hFt
  let W (s : ℝ) : ℝ≥0∞ := U (Ico 0 s)
  have hW : Monotone W := fun _ _ hab => measure_mono (Ico_subset_Ico_right hab)
  have hJoint : Measurable (Function.uncurry (fun u t : ℝ => W (t-u))) :=
    hW.measurable.comp (measurable_snd.sub measurable_fst)
  have hCut (t : ℝ) :
      (∫⁻ u in Ioo 0 x, W (t-u) ∂volume) =
        ∫⁻ u in Ioo 0 (min x t), U (Ico 0 (t-u)) ∂volume := by
    have hRep : (fun u : ℝ => W (t-u)) = (Iio t).indicator (fun u => W (t-u)) := by
      funext u
      by_cases h : u < t
      · simp [h]
      · have hz : Ico 0 (t-u) = ∅ := Ico_eq_empty_of_le (sub_nonpos.mpr (not_lt.mp h))
        rw [indicator_of_notMem (show u ∉ Iio t from h)]
        change U (Ico 0 (t-u)) = 0
        rw [hz, measure_empty]
    have hInter : Iio t ∩ Ioo (0 : ℝ) x = Ioo 0 (min x t) := by
      ext u
      constructor
      · rintro ⟨ht, h0, hx⟩
        exact ⟨h0, lt_min hx ht⟩
      · rintro ⟨h0, h⟩
        exact ⟨h.trans_le (min_le_right _ _), h0, h.trans_le (min_le_left _ _)⟩
    calc
      _ = (∫⁻ u in Ioo 0 x, (Iio t).indicator (fun u => W (t-u)) u ∂volume) :=
        congrArg (fun f : ℝ → ℝ≥0∞ => ∫⁻ u in Ioo 0 x, f u ∂volume) hRep
      _ = (∫⁻ u in Iio t ∩ Ioo 0 x, W (t-u) ∂volume) :=
        setLIntegral_indicator measurableSet_Iio _
      _ = _ := by rw [hInter]
  calc
    _ = (∫⁻ u in Ioo 0 x, PiH (Ioi u) ∂volume) := hArea
    _ = (∫⁻ u in Ioo 0 x, (∫⁻ t : ℝ, W (t-u) ∂Pi) ∂volume) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      exact (hV u hu.1).trans (hReorderTail u)
    _ = (∫⁻ t : ℝ, (∫⁻ u in Ioo 0 x, W (t-u) ∂volume) ∂Pi) :=
      lintegral_lintegral_swap (μ := volume.restrict (Ioo 0 x))
        (ν := Pi) hJoint.aemeasurable
    _ = _ := lintegral_congr hCut


