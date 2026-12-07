-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_finite_population_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:49:00.049963+00:00
-- url     : https://prove2.me/submissions/4f9f23d4-6ce6-44bc-9c5e-3a5b80395eeb

import Theorems.hex_78.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_actual_occupation_clock_right_continuous_before_positive_band_end
import Theorems.hex_de.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_at_flat_or_infinite_endpoint
import Theorems.hex_df.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_occupation_tails_after_endpoint
import Theorems.hex_7a.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_actual_signed_reverse_clock_transport_at_finite_compensated_cutoff
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hYm : Measurable (fun t : Time => Y t w))
    (hEnd : Y b w = 0 ∨ Y b w = ⊤)
    (hAbs : ∀ t ≥ b, Y t w = Y b w)
    (hBand : ∀ t < b, ∃ d D : Time, 0 < d ∧ d ≤ D ∧
      ∀ s ≤ t, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass))
    (q a : Time) (hq : 0 < q) (c : ℝ) :
    let A := Clock.occupation Y w
    let θ := Clock.inverse A
    let K (r : ℝ) := (Y r.toNNReal w).toReal *
      (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
    let U (s : Mass) := if θ s = ⊤ then 0 else Y (θ s).toNNReal w
    let R := if θ a = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
      (expNegMass q (Y (θ a).toNNReal w)).toReal - ∫ r in Ioc (0 : ℝ) (θ a).toReal, K r
    R = (expNegMass q (U a)).toReal - c * ∫ s in Ioc (0 : ℝ) (min (a : Mass) (A b)).toReal,
      (expNegMass q (U (ENNReal.ofReal s))).toReal := by
  let A := Clock.occupation Y w
  let θ := Clock.inverse A
  let K (r : ℝ) := (Y r.toNNReal w).toReal *
    (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
  let U (s : Mass) := if θ s = ⊤ then 0 else Y (θ s).toNNReal w
  have hRight (t : Time) (ht : t < b) : ContinuousWithinAt A (Ici t) t := by
    obtain ⟨r,hr,hrb⟩ := exists_between ht
    obtain ⟨d,D,hd,hdD,hD⟩ := hBand r hrb
    exact Kyprianou.Ch10.LampertiRepair.actual_occupation_clock_right_continuous_before_positive_band_end Y w r hYm d D hd hdD hD t hr
  have hEnds (a : Time) := Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint Y w b a hRight
  have hTail := Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint Y w b hAbs
  have hFn (l : Mass) (hl : l ≤ A b) (hFin : l ≠ ⊤) :
      (∫ s in Ioc (0 : ℝ) l.toReal,(expNegMass q (Y (θ (ENNReal.ofReal s)).toNNReal w)).toReal) =
        ∫ s in Ioc (0 : ℝ) l.toReal,(expNegMass q (U (ENNReal.ofReal s))).toReal := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hsL : ENNReal.ofReal s < l := by
      rw [← ENNReal.ofReal_toReal hFin]
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hs.2,hs.1.trans hs.2⟩
    have H := (hEnds s.toNNReal).1 (show (s.toNNReal : Mass) < A b from hsL.trans_le hl)
    have hF : θ (ENNReal.ofReal s) ≠ ⊤ := ne_top_of_lt H.1
    simp only [U,hF,if_false]
  change (if θ (a : Mass) = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
      (expNegMass q (Y (θ (a : Mass)).toNNReal w)).toReal -
        ∫ r in Ioc (0 : ℝ) (θ (a : Mass)).toReal, K r) =
    (expNegMass q (U (a : Mass))).toReal -
      c * ∫ s in Ioc (0 : ℝ) (min (a : Mass) (A b)).toReal,
        (expNegMass q (U (ENNReal.ofReal s))).toReal
  by_cases hab : (a : Mass) < A b
  · have H := (hEnds a).1 hab
    have htn : θ a ≠ ⊤ := ne_top_of_lt H.1
    have hc := ENNReal.coe_toNNReal htn
    have hθb : (θ a).toNNReal < b := ENNReal.coe_lt_coe.mp (hc.symm ▸ H.1)
    have hTr := Kyprianou.Ch10.LampertiRepair.actual_signed_reverse_clock_transport_at_finite_compensated_cutoff Y w (θ a).toNNReal hYm
      (by rw [H.2]; exact ENNReal.coe_ne_top) q hq c (fun t ht => hBand t (ht.trans hθb))
    change (∫ r in Ioc (0:ℝ) (θ a).toReal, K r) =
      c * ∫ s in Ioc (0:ℝ) (A (θ a).toNNReal).toReal,
        (expNegMass q (Y (θ (ENNReal.ofReal s)).toNNReal w)).toReal at hTr
    rw [show A (θ (a : Mass)).toNNReal = (a : Mass) from H.2,hFn (a : Mass) hab.le ENNReal.coe_ne_top] at hTr
    simp only [htn,if_false,U,min_eq_left hab.le,hTr]
  · have hba := le_of_not_gt hab
    have hbFin : A b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hba
    have hTr := Kyprianou.Ch10.LampertiRepair.actual_signed_reverse_clock_transport_at_finite_compensated_cutoff Y w b hYm hbFin q hq c hBand
    change (∫ r in Ioc (0:ℝ) (b : ℝ), K r) =
      c * ∫ s in Ioc (0:ℝ) (A b).toReal,(expNegMass q (Y (θ (ENNReal.ofReal s)).toNNReal w)).toReal at hTr
    rw [hFn (A b) le_rfl hbFin] at hTr
    rcases hEnd with h0 | htop
    · have hθtop : θ a = ⊤ := ((hEnds a).2 hba).1 (hTail.1 h0)
      have hSplit : (∫ r in Ioi (0:ℝ), K r) = ∫ r in Ioc (0:ℝ) (b:ℝ), K r := by
        let V := Ioc (0:ℝ) (b:ℝ)
        have hK0 : ∀ r ∈ Ioi (0:ℝ), K r = V.indicator K r := by
          intro r hr
          by_cases h : r ∈ V
          · exact (indicator_of_mem h _).symm
          · have hbr : (b:ℝ) ≤ r := (lt_of_not_ge (fun z => h ⟨hr,z⟩)).le
            have htr : b ≤ r.toNNReal := NNReal.coe_le_coe.mp (by
              rw [Real.coe_toNNReal _ hr.le]; exact hbr)
            simp only [indicator_of_notMem h,K,hAbs _ htr,h0,ENNReal.toReal_zero,zero_mul]
        rw [setIntegral_congr_fun measurableSet_Ioi hK0,integral_indicator measurableSet_Ioc]
        rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]
      simp only [hθtop,if_pos,U,min_eq_right hba,hSplit,hTr,expNegMass_zero_finite]
      simp [expNegMass]
    · have hθb : θ a = (b : Mass) := ((hEnds a).2 hba).2 (hTail.2 htop)
      simp only [hθb,ENNReal.coe_ne_top,if_false,ENNReal.toNNReal_coe,ENNReal.coe_toReal,U,
        min_eq_right hba,hTr]
