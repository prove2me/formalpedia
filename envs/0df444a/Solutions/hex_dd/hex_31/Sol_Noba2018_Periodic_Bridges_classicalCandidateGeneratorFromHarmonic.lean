-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCandidateGeneratorFromHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:36:59.703609+00:00
-- url     : https://prove2.me/submissions/65678b2b-0878-4861-b6f6-a3b6651a4864

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d9.hex_4d.Thm_Noba2018_Periodic_Bridges_classicalAffineScaleGap
import Theorems.hex_3d.hex_2a.Thm_Noba2018_Periodic_Bridges_discountedGeneratorGap
import Theorems.hex_64.hex_69.Thm_AvramDividend_Classical_barrierValue_generatorIntegrable_above
import Theorems.hex_79.hex_ab.Thm_AvramDividend_Classical_vcstar_iteratedDeriv_two_eq_zero_above_cstar
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (d : ℝ) (hd : 0 < d) (hdFit : scaleDeriv W (classicalBarrier W) = (d : EReal))
    (hGrad : ∀ x > classicalBarrier W, d ≤ deriv W x)
    (hW1 : ∀ x > 0, DifferentiableAt ℝ W x)
    (hW2 : ∀ x > classicalBarrier W, 0 ≤ iteratedDeriv 2 W x)
    (hMono : MonotoneOn (deriv W) (Ioi (classicalBarrier W)))
    (hH : ∀ x > 0, L.GeneratorIntegrable W x ∧ discountedGenerator L q W x = 0) :
    ∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0 := by
  let c := classicalBarrier W
  let v := vcstar W
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  intro x hx
  have hx0 : 0 < x := hc.trans_lt hx
  let e := deriv W x
  have hde : d ≤ e := hGrad x hx
  have he : 0 < e := hd.trans_le hde
  let G (t : ℝ) := e⁻¹*W t
  have hV0 (z : ℝ) (hz : z < 0) : v z = 0 := by simp [v,vcstar,barrierValue,hz]
  have hV1 (z : ℝ) (hz : z ∈ Icc 0 c) : v z = W z/d := by
    have H := hdFit
    change scaleDeriv W c = (d : EReal) at H
    change barrierValue W c z = _
    rw [barrierValue,if_neg (not_lt_of_ge hz.1),if_pos hz.2,H]
    simp [divE]
  have hV2 (z : ℝ) (hz : z ∈ Icc c x) : v z = z-c+W c/d := by
    by_cases hz' : z = c
    · subst z
      simpa using hV1 c ⟨hc,le_rfl⟩
    · have hcz := lt_of_le_of_ne hz.1 (Ne.symm (show z ≠ c from hz'))
      have hz0 := hc.trans_lt hcz
      have H := hdFit
      change scaleDeriv W c = (d : EReal) at H
      change barrierValue W c z = _
      rw [barrierValue,if_neg (not_lt_of_ge hz0.le),if_neg hcz.not_ge,H]
      simp [divE]
  obtain ⟨h0,hGap⟩ := Noba2018.Periodic.Bridges.classicalAffineScaleGap W v c x d e hc hx hd hde
    hW.1 hV0 hW.2.1 hW.2.2.2.1 (hW.2.2.1.mono fun _ hy => hc.trans hy.1)
    (fun z hz => hW1 z (hc.trans_lt hz.1))
    (fun z hz => hMono hz.1 hx hz.2.le) hV1 hV2
  have vI : L.GeneratorIntegrable v x :=
    barrierValue_generatorIntegrable_above L q W hW c x hc hx
  obtain ⟨wI,wH⟩ := hH x hx0
  have hvD : deriv v x = 1 := by
    have h : HasDerivAt v 1 x := by
      apply (((hasDerivAt_id x).sub_const c).add_const (divE (W c) (scaleDeriv W c))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy
      change barrierValue W c y = _
      simp [barrierValue,not_lt_of_ge (hc.trans (show c < y from hy).le), (show c < y from hy).not_ge]
    exact h.deriv
  have hgD : deriv G x = 1 := by
    dsimp [G]
    rw [deriv_const_mul_field,show deriv W x = e from rfl,inv_mul_cancel₀ he.ne']
  have hvD2 : iteratedDeriv 2 v x = 0 := vcstar_iteratedDeriv_two_eq_zero_above_cstar W x hx
  have hgD2 : 0 ≤ iteratedDeriv 2 G x := by
    dsimp [G]
    rw [iteratedDeriv_const_mul_field]
    exact mul_nonneg (inv_nonneg.mpr he.le) (hW2 x hx)
  have hJ : SpectrallyNegativeLevy.generatorIntegrand G x =
      fun z => e⁻¹*SpectrallyNegativeLevy.generatorIntegrand W x z := by
    funext z
    dsimp [SpectrallyNegativeLevy.generatorIntegrand,G]
    rw [deriv_const_mul_field]
    ring
  have gI : L.GeneratorIntegrable G x := by
    unfold SpectrallyNegativeLevy.GeneratorIntegrable
    rw [hJ]
    exact wI.const_mul _
  have gH : discountedGenerator L q G x = 0 := by
    unfold discountedGenerator SpectrallyNegativeLevy.generator at *
    rw [hJ,integral_const_mul]
    dsimp [G]
    rw [iteratedDeriv_const_mul_field,deriv_const_mul_field]
    calc
      _ = e⁻¹*(L.σ^2/2*iteratedDeriv 2 W x+L.c*deriv W x+
        (∫ z in Iio (0:ℝ),SpectrallyNegativeLevy.generatorIntegrand W x z ∂L.ν)-q*W x) := by ring
      _ = 0 := by rw [wH,mul_zero]
  have hc0 : 0 ≤ v x-G x := by simpa [G,div_eq_mul_inv,mul_comm] using h0
  have hGap' (z : ℝ) (hz : z ≤ x) : v z-G z ≤ v x-G x := by
    simpa [G,div_eq_mul_inv,mul_comm] using hGap z hz
  have hJg := Noba2018.Periodic.Bridges.discountedGeneratorGap L q x hq v G vI gI
    (hvD.trans hgD.symm) (by rw [hvD2]; exact hgD2) hc0 hGap'
  exact ⟨vI,hJg.trans_eq gH⟩
