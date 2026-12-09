-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedScaleRatioLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:04:14.656016+00:00
-- url     : https://prove2.me/submissions/3905ac38-4488-4c3e-98cc-a2014c87c596

import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_cb.hex_24.Thm_Renaud2019_Parisian_Bridges_discountedExitExhaustion
import Theorems.hex_d7.hex_17.Thm_Renaud2019_Parisian_Bridges_lowerExitClockExhaustion
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (a x c : ℝ) (hx : x ≤ a) (hc : 0 ≤ x+c) (ha : 0 < a+c) :
    (Tendsto (fun n : ℕ => W (x+c+n)/W (a+c+n)) atTop (𝓝 (Real.exp (-phi L r*(a-x))))) ∧
      ∀ n : ℕ, W (x+c+n)/W (a+c+n) ≤ 1 := by
  let T := firstUp L x a
  let A (n : ℕ) := twoSidedExitDownTimeCorrected L (-(x+c+n))
  have hTN : T = twoSidedExitUpTimeCorrected L (a-x) := by
    funext w
    simp [T,firstUp,hx]
  have hTm : Measurable T := by
    rw [hTN]
    exact (chat03_both_named_passage_clocks_measurable L 0 (a-x)).1
  obtain ⟨hAm, hAm', hAc⟩ := Bridges.lowerExitClockExhaustion L x c
  let g (w : Ω) := finiteDiscount r (T w)
  have hg : Measurable g := by
    exact Measurable.ite (measurableSet_eq_fun hTm measurable_const) measurable_const
      (measurable_const.mul hTm.ennreal_toReal).exp.ennreal_ofReal
  have ht := Bridges.discountedExitExhaustion P T A hTm hAm hAm'
    (fun w h => by
      let t := (T w).toNNReal
      have ht : (t : ℝ≥0∞) = T w := ENNReal.coe_toNNReal (ne_of_lt h)
      obtain ⟨n,hn⟩ := hAc w t
      exact ⟨n,ht ▸ hn⟩)
    g hg (fun w hw => by simp [g,finiteDiscount,hw])
  have hgE := (first_passage L hL r hr.le).2 x a hx
  change (∫⁻ w, g w ∂P) = _ at hgE
  rw [hgE] at ht
  have hN : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have hEq (n : ℕ) :
      (∫⁻ w, if T w < A n w then g w else 0 ∂P)
        = ENNReal.ofReal (W (x+c+n)/W (a+c+n)) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hQ := (Noba2018.Periodic.two_sided_exit L hN r 1 hr zero_lt_one W V hW hV
      (a+c+n) (by linarith) (x+c+n) ⟨by linarith, by linarith⟩).1
    rw [← hQ]
    unfold twoSidedExitExpectationCorrected
    have he : a+c+n-(x+c+n) = a-x := by ring
    rw [he]
    apply lintegral_congr
    intro w
    simp only [A,g,hTN]
    split_ifs with h
    · have hne : twoSidedExitUpTimeCorrected L (a-x) w ≠ ⊤ := ne_of_lt (h.trans_le le_top)
      rw [finiteDiscount, if_neg hne]
      congr 2
      ring
    · rfl
  simp_rw [hEq] at ht
  have hh := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  have hn (n : ℕ) : 0 ≤ W (x+c+n)/W (a+c+n) := by
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (hW.2.1 _ (by linarith)) (hW.2.1 _ (by linarith))
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def, ENNReal.toReal_ofReal (hn _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hh
  · intro n
    have H : ENNReal.ofReal (W (x+c+n)/W (a+c+n)) ≤ ENNReal.ofReal 1 := by
      rw [← hEq n, ENNReal.ofReal_one]
      calc
        _ ≤ ∫⁻ _ : Ω, 1 ∂P := by
          apply lintegral_mono
          intro w
          have hg1 : g w ≤ 1 := by
            unfold g finiteDiscount
            split
            · exact zero_le
            · rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ENNReal.toReal_nonneg))
          change (if T w < A n w then g w else 0) ≤ 1
          by_cases h : T w < A n w <;> simp [h,hg1]
        _ = 1 := by letI : IsProbabilityMeasure P := L.isProbability; simp
    exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one' ℝ)).mp H
