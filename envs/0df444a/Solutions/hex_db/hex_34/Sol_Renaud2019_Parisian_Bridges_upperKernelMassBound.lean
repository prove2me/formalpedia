-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.upperKernelMassBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:18:28.19395+00:00
-- url     : https://prove2.me/submissions/d8e084a5-ca37-44f7-80dd-dd483d3d9a14

import Theorems.hex_71.hex_e4.Thm_Renaud2019_Parisian_Bridges_upperKilledPotentialTest
import Theorems.hex_34.hex_e6.Thm_Renaud2019_Parisian_Bridges_discountedTimeMass
import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r p : ℝ) (hr : 0 < r) (hp : 0 ≤ p) (hpr : p ≤ r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (hmW : Measurable W) (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a) :
    ENNReal.ofReal p * (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal
      (Real.exp (-phi L r*(a-x))*W (a-y)-W (x-y))) ≤
        ENNReal.ofReal (1-Real.exp (-phi L r*a)) := by
  classical
  let T := firstUp L x a
  let d (s : ℝ≥0) := ENNReal.ofReal (Real.exp (-r*(s:ℝ)))
  let e := Real.exp (-phi L r*(a-x))
  have hroot := (first_passage L hL r hr.le).1.1.1
  letI : IsProbabilityMeasure P := L.isProbability
  letI : SFinite positiveTimeLebesgue := by unfold positiveTimeLebesgue; infer_instance
  have ht : Measurable T := by
    change Measurable (firstUp L x a)
    rw [show firstUp L x a = twoSidedExitUpTimeCorrected L (a-x) from
      funext (fun w => by simp [firstUp,hxa])]
    exact (chat03_both_named_passage_clocks_measurable L 0 (a-x)).1
  have hd : Measurable d := (measurable_const.mul measurable_subtype_coe).exp.ennreal_ofReal
  let B (z : ℝ≥0 × Ω) := if (z.1:ℝ≥0∞) < T z.2 then d z.1 else 0
  have hB : Measurable B := Measurable.ite
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (ht.comp measurable_snd))
    (hd.comp measurable_fst) measurable_const
  have H := Bridges.upperKilledPotentialTest L hL r hr W V hW hV hmW a x ha hxa
    (fun _ => 1) measurable_const (fun _ => le_rfl)
  simp only [mul_one] at H
  rw [← H]
  have hT (s : ℝ≥0) : (∫⁻ w, d s*(if (s:ℝ≥0∞) < T w ∧ 0 ≤ x+L.X s w then 1 else 0) ∂P)
      ≤ ∫⁻ w, B (s,w) ∂P := by
    apply lintegral_mono
    intro w
    by_cases h : (s:ℝ≥0∞) < T w <;> by_cases hw : 0 ≤ x+L.X s w <;> simp [h,hw,B]
  have hg (w : Ω) : finiteDiscount r (T w) ≤ 1 := by
    unfold finiteDiscount
    split
    · exact zero_le
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hr.le) ENNReal.toReal_nonneg))
  have hgm : Measurable (fun w => finiteDiscount r (T w)) := Measurable.ite
    (measurableSet_eq_fun ht measurable_const) measurable_const
    ((measurable_const.mul ht.ennreal_toReal).exp.ennreal_ofReal)
  have hgFin : (∫⁻ w, finiteDiscount r (T w) ∂P) ≠ ⊤ :=
    ne_of_lt ((lintegral_mono hg).trans_lt (by simp))
  calc
    _ ≤ ENNReal.ofReal r * (∫⁻ s, ∫⁻ w, B (s,w) ∂P ∂positiveTimeLebesgue) := by
      have hJ : (∫⁻ s, d s*(∫⁻ w, if (s:ℝ≥0∞) < T w ∧ 0 ≤ x+L.X s w then (1:ℝ≥0∞) else 0 ∂P)
            ∂positiveTimeLebesgue) ≤ ∫⁻ s, ∫⁻ w, B (s,w) ∂P ∂positiveTimeLebesgue := by
        apply lintegral_mono
        intro s
        have hK : Measurable (fun w => if (s:ℝ≥0∞) < T w ∧ 0 ≤ x+L.X s w then (1:ℝ≥0∞) else 0) :=
          Measurable.ite ((measurableSet_lt measurable_const ht).inter
            (measurableSet_le measurable_const (measurable_const.add ((L.adapted s).mono (𝓕.le s) le_rfl))))
            measurable_const measurable_const
        dsimp only
        rw [← lintegral_const_mul _ hK]
        exact hT s
      have hpR := ENNReal.ofReal_le_ofReal hpr
      change ENNReal.ofReal p * _ ≤ _
      gcongr
    _ = ∫⁻ w, 1-finiteDiscount r (T w) ∂P := by
      rw [lintegral_lintegral_swap hB.aemeasurable]
      have hM : Measurable (fun w => ∫⁻ s, B (s,w) ∂positiveTimeLebesgue) :=
        (hB.comp measurable_swap).lintegral_prod_right'
      rw [← lintegral_const_mul _ hM]
      exact lintegral_congr (fun w => Bridges.discountedTimeMass r hr (T w))
    _ = 1 - ENNReal.ofReal e := by
      rw [lintegral_sub hgm hgFin (Eventually.of_forall hg),
        (first_passage L hL r hr.le).2 x a hxa]
      simp [e]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hh : Real.exp (-phi L r*a) ≤ e := Real.exp_le_exp.mpr (by
        change -phi L r*a ≤ -phi L r*(a-x)
        have H := mul_nonneg hroot hx
        nlinarith)
      linarith
