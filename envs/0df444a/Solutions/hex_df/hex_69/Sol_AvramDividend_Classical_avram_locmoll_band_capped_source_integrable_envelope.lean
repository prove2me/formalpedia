-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_capped_source_integrable_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:28:25.289805+00:00
-- url     : https://prove2.me/submissions/1633d253-f282-40c3-90e7-778dcd103ca7

import Mathlib
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_2e.hex_d6.Thm_AvramDividend_Classical_avram_gledger74_measurable_original_clipped_NNReal_clock_to_real
import Theorems.hex_c7.hex_52.Thm_AvramDividend_Classical_avram_locmoll_band_clock_cash_integrable
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_d5.hex_ee.Thm_AvramDividend_Classical_avram_locmoll_band_clock_le_ruin
import Theorems.hex_40.hex_b7.Thm_AvramDividend_Classical_avram_locmoll_band_source_row_bound
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_a5.hex_fe.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_mass_le_cash
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    ∃ B : Ω → ℝ, Integrable B P ∧
      (∀ n, AEStronglyMeasurable (Source n) P) ∧
      (∀ n, ∀ᵐ ω ∂P, ‖Source n ω‖ ≤ B ω) := by 
  intro Cash f Source
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨hf,M,K,hM,hK,hbound,hLip⟩ := avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  let v : ℕ → ℕ → Ω → ℝ≥0 := fun n i ω => min ((i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)) (θ ω)
  let E : ℕ → ℕ → Ω → ℝ := fun n i ω => Real.exp (-(q*(v n i ω : ℝ)))
  let Y : ℕ → ℕ → Ω → ℝ := fun n i ω => x+X.X (v n i ω) ω-rightLimit D (v n i ω) ω
  let Z : ℕ → ℕ → Ω → ℝ := fun n i ω => x+X.X (v n (i+1) ω) ω-rightLimit D (v n i ω) ω
  have hθtop : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hobs (n i : ℕ) : Measurable (fun ω => X.X (v n i ω) ω) ∧
      Measurable (fun ω => rightLimit D (v n i ω) ω) := by
    simpa only [v,mul_div_assoc] using avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
      X hX D hD.1.1 θ hstop (T.toNNReal / ((n : ℝ≥0)+1)) i
  have hE (n i : ℕ) : Measurable (E n i) :=
    Real.measurable_exp.comp ((measurable_const.mul
      (avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hθtop _)).neg)
  have hY (n i : ℕ) : Measurable (Y n i) := (measurable_const.add (hobs n i).1).sub (hobs n i).2
  have hZ (n i : ℕ) : Measurable (Z n i) := (measurable_const.add (hobs n (i+1)).1).sub (hobs n i).2
  have hfm : Measurable f := hf.measurable
  have hS : ∀ n, AEStronglyMeasurable (Source n) P := by
    intro n
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ =>
      (((hE n (i+1)).sub (hE n i)).mul (hfm.comp (hY n i))).add
      ((hE n (i+1)).mul ((hfm.comp (hZ n i)).sub (hfm.comp (hY n i)))))
  have hCash : Integrable Cash P := avram_locmoll_band_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  refine ⟨fun ω => 2*M+(K*Real.exp (q*T))*Cash ω,
    (integrable_const _).add (hCash.const_mul _),hS,?_⟩
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  obtain ⟨hm,hz,he⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal id
  have hv : Monotone (fun i => v n i ω) := fun i j hij => min_le_min (hm n hij) le_rfl
  have h0 : v n 0 ω = 0 := by simp [v]
  have hN : v n (n+1) ω = θ ω := by
    change min (((n+1 : ℕ) : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)) (θ ω) = _
    rw [show (((n+1 : ℕ) : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)) = T.toNNReal from he n,min_eq_right (hθle ω)]
  have hr := avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix ω
  have hrow := avram_locmoll_band_source_row_bound X x q hq.le D hD.1.1 ω (θ ω) hr
    f M K hM hK hbound hLip (fun i => v n i ω) (n+1) hv h0 hN
    (avram_locmoll_band_clipped_grid_unique T.toNNReal (θ ω) (hθle ω) id n)
  have hθT : (θ ω : ℝ) ≤ T := by
    simpa only [Real.coe_toNNReal _ hT] using (NNReal.coe_le_coe.mpr (hθle ω))
  have hmass := avram_locmoll_band_eligible_measure_mass_le_cash X x q hq.le D hD.1.1 ω (θ ω) T hθT
  exact hrow.trans (by
    change _ ≤ 2*M+(K*Real.exp (q*T))*Cash ω
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hmass hK) _)
