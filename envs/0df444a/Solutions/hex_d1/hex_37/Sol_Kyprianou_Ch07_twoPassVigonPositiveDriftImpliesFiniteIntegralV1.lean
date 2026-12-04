-- Prove2me | solution 1 for Kyprianou.Ch07.twoPassVigonPositiveDriftImpliesFiniteIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:37:50.179388+00:00
-- url     : https://prove2.me/submissions/a7cf4dd1-357e-421a-8ee7-56bfc19fbb5e

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Pi PiPos PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ) (d : ℝ) (c C D : NNReal)
    (hData :
      0 < d ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
      Measurable Aminus ∧
      Pi.restrict (Ioc 0 1) ≤ PiPos.restrict (Ioc 0 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 → d ≤ Aplus t ∧ 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 →
        ENNReal.ofReal (Aminus t) ≤ (C : ENNReal) *
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 →
        (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) ≤
          (D : ENNReal) * (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi)) ∧
      (c : ENNReal) * (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos)
        ≤ ENNReal.ofReal (Aplus 1)) :
    (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤ := by
  classical
  obtain ⟨hd, hc, hC, hD, hm, hDom, hA, hDown, hB, hUp⟩ := hData
  let B (t : ℝ) : ENNReal := ∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi
  let L : ℝ := (C : ℝ) * (1/d) * (D : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLfin : ENNReal.ofReal L < ⊤ := ENNReal.ofReal_lt_top
  have hC0 : 0 ≤ (C:ℝ) := NNReal.coe_nonneg _
  have hD0 : 0 ≤ (D:ℝ) := NNReal.coe_nonneg _
  have hOne : 0 ≤ 1/d := by positivity
  have hU (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ENNReal.ofReal (Aminus t) ≤ ENNReal.ofReal L * B t := by
    have hh : (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg) ≤
        ENNReal.ofReal (1/d) * ∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg := by
      rw [← lintegral_const_mul _ (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (z * min t z)))]
      apply setLIntegral_mono' measurableSet_Ioc
      intro z hz
      rw [← ENNReal.ofReal_mul hOne]
      apply ENNReal.ofReal_le_ofReal
      have hdz := (hA z hz).1
      have hzpos : 0 < z := hz.1
      have htpos : 0 < t := ht.1
      have hn : 0 ≤ z * min t z := mul_nonneg hzpos.le (le_min htpos.le hzpos.le)
      calc
        _ ≤ z * min t z / d := div_le_div_of_nonneg_left hn hd hdz
        _ = _ := by ring
    calc
      _ ≤ (C : ENNReal) * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg) := hDown t ht
      _ ≤ (C : ENNReal) * (ENNReal.ofReal (1/d) * ∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) :=
        mul_le_mul' le_rfl hh
      _ ≤ (C : ENNReal) * (ENNReal.ofReal (1/d) * ((D : ENNReal) * B t)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hB t ht))
      _ = _ := by
        rw [show ENNReal.ofReal L = (C : ENNReal) * ENNReal.ofReal (1/d) * (D : ENNReal) by
          dsimp only [L]
          rw [ENNReal.ofReal_mul (mul_nonneg hC0 hOne), ENNReal.ofReal_mul hC0]
          simp]
        ac_rfl
  let f (t : ℝ) : ENNReal := ENNReal.ofReal (t^2 / Aminus t)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).div hm)
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ENNReal.ofReal (t^2) / B t ≤ ENNReal.ofReal L * f t := by
    by_cases htop : B t = ⊤
    · simp [htop]
    have ha : 0 < Aminus t := (hA t ht).2
    have hbfin : ENNReal.ofReal L * B t ≠ ⊤ :=
      (ENNReal.mul_lt_top hLfin (lt_top_iff_ne_top.mpr htop)).ne
    have hr := ENNReal.toReal_mono hbfin (hU t ht)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hL.le] at hr
    have hbpos : 0 < (B t).toReal := by
      by_contra! hh
      have := mul_nonpos_of_nonneg_of_nonpos hL.le hh
      linarith
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_div_of_pos hbpos]
    change ENNReal.ofReal (t^2 / (B t).toReal) ≤ ENNReal.ofReal L * ENNReal.ofReal (t^2 / Aminus t)
    rw [← ENNReal.ofReal_mul hL.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hbpos ha).mpr
    calc
      t^2 * Aminus t ≤ t^2 * (L * (B t).toReal) :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg t)
      _ = _ := by ring
  have hFin : (∫⁻ t : ℝ in Ioc 0 1, f t ∂PiPos) < ⊤ := by
    by_contra! hh
    have ht : (∫⁻ t : ℝ in Ioc 0 1, f t ∂PiPos) = ⊤ := top_unique hh
    change (c : ENNReal) * (∫⁻ t : ℝ in Ioc 0 1, f t ∂PiPos) ≤ ENNReal.ofReal (Aplus 1) at hUp
    have hcne : (c : ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
    rw [ht, ENNReal.mul_top hcne] at hUp
    exact ENNReal.ofReal_ne_top (top_unique hUp)
  change (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2) / B t ∂Pi) < ⊤
  calc
    _ ≤ ∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal L * f t ∂Pi :=
      setLIntegral_mono' measurableSet_Ioc hPoint
    _ = ENNReal.ofReal L * ∫⁻ t : ℝ in Ioc 0 1, f t ∂Pi :=
      lintegral_const_mul _ hf
    _ ≤ ENNReal.ofReal L * ∫⁻ t : ℝ in Ioc 0 1, f t ∂PiPos :=
      mul_le_mul' le_rfl (lintegral_mono' hDom le_rfl)
    _ < ⊤ := ENNReal.mul_lt_top hLfin hFin
