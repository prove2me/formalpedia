-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_top_original_stopped_reward_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:41:31.99783+00:00
-- url     : https://prove2.me/submissions/522580e3-0338-4199-844e-336a6c767794

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_63.hex_50.Thm_AvramDividend_Classical_avram_locmoll_rightCont_levy_same_paths
import Theorems.hex_22.hex_09.Thm_AvramDividend_Classical_avram_locmoll_stopped_dividend_strategy_min
import Theorems.hex_83.hex_74.Thm_AvramDividend_Classical_avram_locmoll_frozen_dividend_measure_prefix
import Theorems.hex_13.hex_c4.Thm_AvramDividend_Classical_avram_locmoll_shifted_frozen_strategy
import Theorems.hex_3f.hex_d2.Thm_AvramDividend_Classical_avram_locmoll_top_smooth_sandwich
import Theorems.hex_a4.hex_5f.Thm_AvramDividend_Classical_avram_locmoll_uniform_buffer_band_clocks
import Theorems.hex_c7.hex_52.Thm_AvramDividend_Classical_avram_locmoll_band_clock_cash_integrable
import Theorems.hex_c3.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_clock_terminal_integrable
import Theorems.hex_78.hex_e8.Thm_AvramDividend_Classical_avram_locmoll_band_terminal_cash_budget
import Theorems.hex_19.hex_3c.Thm_AvramDividend_Classical_avram_locmoll_shifted_frozen_terminal_dominates
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Verify a bounded stopped reward by freezing dividends and adding a vanishing capital buffer. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y})
    (hw_gen : ∀ y : ℝ, 0 < y →
      X.GeneratorIntegrable w y ∧ X.generator w y - q*w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x ⊤ D)
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (H : ℝ≥0) (τ : Ω → ℝ≥0) (hτle : ∀ ω, τ ω ≤ H)
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) :
    let F : Ω → ℝ := fun ω => Real.exp (-(q*(τ ω : ℝ))) *
      w (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x+X.X (τ ω) ω-rightLimit D (τ ω) ω
        else riskProcess X x D (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ ENNReal.ofReal (w x) := by
  intro F
  obtain ⟨Y,hYX,hYc,hYσ,hYν,hY⟩ := avram_locmoll_rightCont_levy_same_paths X hX
  have hYBV : ¬ Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hYσ,hYν] using hBV
  have hYgen : ∀ y : ℝ, 0 < y →
      Y.GeneratorIntegrable w y ∧ Y.generator w y-q*w y≤0 := by
    simpa only [SpectrallyNegativeLevy.GeneratorIntegrable,
      SpectrallyNegativeLevy.generator,hYσ,hYc,hYν] using hw_gen
  let E : ℝ≥0 → Ω → ℝ := fun t ω => D (min t (τ ω)) ω
  obtain ⟨hE,hEpre,hEpost⟩ :=
    avram_locmoll_stopped_dividend_strategy_min 𝓕 D hD.1.1 τ hτstop
  have hτYstop : IsStoppingTime 𝓕.rightCont.rightCont (fun ω => (τ ω : WithTop ℝ≥0)) := by
    simpa only [Filtration.rightCont_self] using hτstop
  have hEq : ∀ ω t, t ≤ τ ω → E t ω = D t ω :=
    fun ω t ht => by simp [E,min_eq_left ht]
  have hR : ∀ ω, rightLimit E (τ ω) ω = E (τ ω) ω := by
    intro ω
    rw [hEpost ω _ le_rfl,hEq ω _ le_rfl]
  have hMeasure : ∀ ω, (dividendMeasure E ω).restrict (Ico 0 (τ ω : ℝ)) =
      (dividendMeasure D ω).restrict (Ico 0 (τ ω : ℝ)) :=
    fun ω => avram_locmoll_frozen_dividend_measure_prefix 𝓕 𝓕.rightCont D E
      hD.1.1 hE ω (τ ω) (hEq ω)
  have hε (e : ℝ) (he : 0 < e) :
      (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ ENNReal.ofReal (w (x+e)+e) := by
    obtain ⟨hAdm,hτY,hfloor⟩ :=
      avram_locmoll_shifted_frozen_strategy X Y hYX x e hx.le he D hD.1 τ hτruin
        E hE (fun _ _ => rfl) hEpre hEpost
    obtain ⟨g,hg,hNonneg,hZero,hGrad,hGen,hSec,hLoss,hSand⟩ :=
      avram_locmoll_top_smooth_sandwich Y q w hw0 hw_cont hw_neg hw_smooth
        hYgen hw_grad e he
    obtain ⟨R,θ,hRgt,hθτ,hprefix,hstop,hev⟩ :=
      avram_locmoll_uniform_buffer_band_clocks Y (x+e) E hE H τ hτle hτYstop e he
        (by linarith) hfloor
    have hx' : 0 < x+e := by linarith
    let Cash (k : ℕ) (ω : Ω) := (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩
      Iic (θ k ω : ℝ), ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal
    let Term (k : ℕ) (ω : Ω) := Real.exp (-(q*(θ k ω : ℝ))) *
      g (if θ k ω = 0 ∨ (θ k ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
        x+e+Y.X (θ k ω) ω-rightLimit E (θ k ω) ω
        else riskProcess Y (x+e) E (θ k ω) ω)
    let A (k : ℕ) (ω : Ω) := ENNReal.ofReal (Term k ω+Cash k ω)
    have hθH (k : ℕ) (ω : Ω) : θ k ω ≤ (H : ℝ).toNNReal := by
      simpa only [Real.toNNReal_coe] using (hθτ k ω).trans (hτle ω)
    have hAm (k : ℕ) : AEMeasurable (A k) P := by
      have hCi : Integrable (Cash k) P :=
        avram_locmoll_band_clock_cash_integrable Y hY hYBV q hq ⊤ (by simp)
          (x+e) hx' le_top E hAdm (H : ℝ) (by positivity) e (R k) he
          (by linarith) (hRgt k) (θ k) (hθH k) (hprefix k) (hstop k)
          g hg hNonneg hZero hGrad (fun y hy _ => hGen y hy) hSec hLoss
      have hTi : Integrable (Term k) P :=
        avram_locmoll_band_clock_terminal_integrable Y hY hYBV q hq ⊤ (by simp)
          (x+e) hx' le_top E hAdm (H : ℝ) (by positivity) e (R k) he
          (by linarith) (hRgt k) (θ k) (hθH k) (hprefix k) (hstop k)
          g hg hNonneg hZero hGrad (fun y hy _ => hGen y hy) hSec hLoss
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hTi.add hCi).aestronglyMeasurable.aemeasurable
    have hBudget (k : ℕ) : (∫⁻ ω, A k ω ∂P) ≤ ENNReal.ofReal (w (x+e)+e) := by
      have h := avram_locmoll_band_terminal_cash_budget Y hY hYBV q hq ⊤ (by simp)
        (x+e) hx' le_top E hAdm (H : ℝ) (by positivity) e (R k) he
        (by linarith) (hRgt k) (θ k) (hθH k) (hprefix k) (hstop k)
        g hg hNonneg hZero hGrad (fun y hy _ => hGen y hy) hSec hLoss
      exact h.trans (ENNReal.ofReal_le_ofReal (add_le_add_left (hSand (x+e)).2 e))
    have hDom (ω : Ω) : ENNReal.ofReal (F ω) ≤ liminf (fun k => A k ω) atTop := by
      let B := Real.exp (-(q*(τ ω : ℝ))) *
        g (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
          x+e+Y.X (τ ω) ω-rightLimit E (τ ω) ω
          else riskProcess Y (x+e) E (τ ω) ω) +
        (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩ Iic (τ ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal
      have hEqB : (fun k => A k ω) =ᶠ[atTop] fun _ => ENNReal.ofReal B := by
        filter_upwards [hev ω] with k hk
        simp only [A,Term,Cash,B,hk]
      rw [liminf_congr hEqB,liminf_const]
      apply ENNReal.ofReal_le_ofReal
      exact avram_locmoll_shifted_frozen_terminal_dominates X Y hYX x e q hq.le
        w g (fun y => (hSand y).1) D E hD hAdm τ hτruin hτY hEq hR hMeasure hjump ω
    exact (lintegral_mono hDom).trans ((lintegral_liminf_le' hAm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hBudget)))
  have hwc : ContinuousAt w x := (hw_cont x hx.le).continuousAt (Ici_mem_nhds hx)
  have ht0 : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hxt : Tendsto (fun e : ℝ => x+e) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add ht0
  have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (w (x+e)+e))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (w x))) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hwc.tendsto.comp hxt).add ht0)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e he
  exact hε e he
