-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_capped_source_generator_expectation_limit_unsigned
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:29:11.031288+00:00
-- url     : https://prove2.me/submissions/b7b2204b-5410-4d76-8805-281969a9302e

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Theorems.hex_2e.hex_d6.Thm_AvramDividend_Classical_avram_gledger74_measurable_original_clipped_NNReal_clock_to_real
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_d5.hex_ee.Thm_AvramDividend_Classical_avram_locmoll_band_clock_le_ruin
import Theorems.hex_a5.hex_fe.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_mass_le_cash
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Theorems.hex_40.hex_b7.Thm_AvramDividend_Classical_avram_locmoll_band_source_row_bound
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
import Theorems.hex_3f.hex_42.Thm_AvramDividend_Classical_avram_locmoll_clipped_grid_masked_difference
import Theorems.hex_ff.hex_c9.Thm_AvramDividend_Classical_avram_locmoll_crossing_weighted_difference_limit
import Theorems.hex_11.hex_6e.Thm_AvramDividend_Classical_avram_locmoll_predictable_masked_kernel_bias
import Theorems.hex_67.hex_13.Thm_AvramDividend_Classical_avram_locmoll_uniform_capped_transition_generator
import Theorems.hex_68.hex_77.Thm_AvramDividend_Classical_avram_locmoll_uniform_cell_bias_sum
import Theorems.hex_64.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_uniform_left_quadrature
import Theorems.hex_4a.hex_76.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero
import Theorems.hex_09.hex_e1.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_original_cadlag_regular_all_times
import Theorems.hex_3d.hex_ec.Thm_AvramDividend_Classical_avram_wave6_08_original_bounded_random_clock_full_stieltjes_cash_integrable
import Theorems.hex_33.hex_d0.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_measurable
import Theorems.hex_a2.hex_76.Thm_AvramDividend_Classical_postPaymentReserve_cadlag_adapted
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
private theorem unsigned_capped_cross_pathwise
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
    (hNonneg : ∀ y : ℝ, 0 ≤ g y) (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    let Raw : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        E (u (i+1)) * f (x + X.X (u (i+1)) ω - rightLimit D (u i) ω) -
          E (u i) * f (Y (u i)) else 0
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n ω, |Source n ω-Raw n ω| ≤ B) ∧
      (∀ ω, Tendsto (fun n => Source n ω-Raw n ω) atTop (𝓝 0)) := by
  intro f Source Raw
  obtain ⟨hf,M,K,hM,hK,hbound,hLip⟩ := avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  have hLip' (a b : ℝ) : |f a-f b| ≤ K*|a-b| := by
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hLip a b h
    · rw [abs_sub_comm a b,abs_sub_comm (f a) (f b),abs_of_nonneg (sub_nonneg.mpr h)]
      exact hLip b a h
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
  have hu := (avram_locmoll_band_uniform_grid_properties T.toNNReal id).1
  have he (r : ℝ≥0) : 0 ≤ E r ∧ E r ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le r.2))⟩
  have hEc : Continuous E := by fun_prop
  have hstep (n i : ℕ) : (u n (i+1) : ℝ) = (u n i : ℝ)+(T.toNNReal : ℝ)/((n : ℝ)+1) := by
    dsimp [u]; push_cast; ring
  have hw : Tendsto (fun n : ℕ => (T.toNNReal : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) := by
    have h := NNReal.continuous_coe.continuousAt.tendsto.comp (avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero T.toNNReal)
    change Tendsto (fun n : ℕ => ((T.toNNReal / ((n : ℝ≥0)+1) : ℝ≥0) : ℝ)) atTop (𝓝 0) at h
    simpa only [NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using h
  have hmesh (ω : Ω) (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1),
      u n i < θ ω → θ ω < u n (i+1) → dist (u n (i+1)) (θ ω) < d := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw d hd
    refine Filter.eventually_atTop.mpr ⟨N,fun n hn i hi hl hr => ?_⟩
    have hh := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
    change |(u n (i+1) : ℝ)-(θ ω : ℝ)| < d
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.le))]
    linarith [hstep n i,NNReal.coe_lt_coe.mpr hl]
  have hpath (ω : Ω) := avram_locmoll_crossing_weighted_difference_limit u hu (θ ω) (fun n => n+1)
    (hmesh ω) (fun t => X.X t ω) E (fun t => x-rightLimit D t ω) f
    ((avram_p2_a_zero_rate_original_cadlag_regular_all_times X ω).2 (θ ω)) hEc.continuousWithinAt
    he M K hM hK hbound hLip'
  let Cross : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    if u n i < θ ω ∧ θ ω < u n (i+1) then E (θ ω)*f (x-rightLimit D (u n i) ω+X.X (θ ω) ω) -
      E (u n (i+1))*f (x-rightLimit D (u n i) ω+X.X (u n (i+1)) ω) else 0
  have hEq (n : ℕ) (ω : Ω) : Source n ω-Raw n ω = Cross n ω := by
    let F : ℝ≥0 → ℝ≥0 → ℝ := fun a b =>
      E b*f (x+X.X b ω-rightLimit D a ω)-E a*f (x+X.X a ω-rightLimit D a ω)
    have h := avram_locmoll_clipped_grid_masked_difference F (fun _ => sub_self _) (u n) (hu n) (θ ω) (n+1)
    convert h using 1
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [Source,F,E,u]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      dsimp [F,Cross]
      split_ifs
      · have ha : ∀ z : ℝ, x+z-rightLimit D (u n i) ω = x-rightLimit D (u n i) ω+z := fun z => by ring
        simp only [ha]
        ring
      · rfl
  refine ⟨2*M,by linarith,fun n ω => ?_,fun ω => ?_⟩
  · rw [hEq]; exact (hpath ω).1 n
  · convert (hpath ω).2 using 1
    funext n
    exact hEq n ω

private theorem unsigned_clock_cash_integrable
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    Integrable Cash P := by 
  dsimp only
  apply avram_wave6_08_original_bounded_random_clock_full_stieltjes_cash_integrable
    X x C D hD q θ T.toNNReal
  · have hm := avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hstop.measurable' T.toNNReal
    have he : (fun ω => ((min T.toNNReal (θ ω) : ℝ≥0) : ℝ)) = (fun ω => (θ ω : ℝ)) := by
      funext ω
      rw [min_eq_right (hθle ω)]
    rw [he] at hm
    exact hm
  · exact hθle

private theorem unsigned_capped_source_integrable_envelope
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
  have hCash : Integrable Cash P := unsigned_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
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

private theorem unsigned_capped_cross_expectation_vanish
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    let Raw : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        E (u (i+1)) * f (x + X.X (u (i+1)) ω - rightLimit D (u i) ω) -
          E (u i) * f (Y (u i)) else 0
    Tendsto (fun n => (∫ ω, Source n ω ∂P) - (∫ ω, Raw n ω ∂P)) atTop (𝓝 0) := by
  intro f Source Raw
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨B,hB,hd,hlim⟩ := unsigned_capped_cross_pathwise X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  obtain ⟨A,hA,hSm,hSd⟩ := unsigned_capped_source_integrable_envelope X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hSi (n : ℕ) : Integrable (Source n) P := hA.mono' (hSm n) (hSd n)
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  have hθm : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hXm (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
  have hDm (t : ℝ≥0) : Measurable (fun ω => rightLimit D t ω) :=
    dividendStrategy_rightLimit_measurable D hD.1.1 t
  have hfm : Measurable f := (hg.continuous.comp (continuous_id.min continuous_const)).measurable
  have hRm (n : ℕ) : Measurable (Raw n) := by
    classical
    apply Finset.measurable_sum
    intro i hi
    have hs : MeasurableSet {ω : Ω | u n i < θ ω} := by
      simpa only [WithTop.coe_lt_coe] using
        (measurableSet_lt measurable_const hθm : MeasurableSet {ω | ((u n i : ℝ≥0) : WithTop ℝ≥0) < θ ω})
    exact Measurable.ite hs ((measurable_const.mul (hfm.comp ((measurable_const.add (hXm _)).sub (hDm _)))).sub
      (measurable_const.mul (hfm.comp ((measurable_const.add (hXm _)).sub (hDm _))))) measurable_const
  let Diff : ℕ → Ω → ℝ := fun n ω => Source n ω-Raw n ω
  have hm (n : ℕ) : AEStronglyMeasurable (Diff n) P := (hSm n).sub (hRm n).aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ ω ∂P, ‖Diff n ω‖ ≤ B := Filter.Eventually.of_forall (hd n)
  have hDi (n : ℕ) : Integrable (Diff n) P := (integrable_const B).mono' (hm n) (hbd n)
  have hRi (n : ℕ) : Integrable (Raw n) P := by
    refine ((hSi n).sub (hDi n)).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [Diff]; ring
  have ht := tendsto_integral_of_dominated_convergence (fun _ : Ω => B) hm
    (integrable_const B) hbd (Filter.Eventually.of_forall hlim)
  have he (n : ℕ) : (∫ ω, Diff n ω ∂P) = (∫ ω, Source n ω ∂P)-(∫ ω, Raw n ω ∂P) :=
    integral_sub (hSi n) (hRi n)
  simpa only [integral_zero,he] using ht

private theorem unsigned_masked_cell_integrable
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω-rightLimit D t ω
    let A : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
        E (u n i)*f (Y (u n i) ω) else 0
    let B : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      (T/((n : ℝ)+1))*E (u n i)*(X.generator g (Y (u n i) ω)-q*g (Y (u n i) ω))
      else 0
    ∀ n i, Integrable (A n i) P ∧ Integrable (B n i) P := by
  classical
  intro f u E Y A B
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨hf, M, K, hM, hK, hbound, hLip⟩ :=
    avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  let r : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hclip (y : ℝ) : clip y ∈ Icc δ R :=
    ⟨le_max_left _ _, max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hrc : ContinuousOn r (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hrc' : Continuous (r ∘ clip) :=
    hrc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclip
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc
  have hLm : 0 ≤ L := (norm_nonneg _).trans (hL δ ⟨le_rfl, (hδx.trans hxR).le⟩)
  have hθm : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hDm (s : ℝ≥0) : Measurable (fun ω => rightLimit D s ω) :=
    dividendStrategy_rightLimit_measurable D hD.1.1 s
  have hXm (s : ℝ≥0) : Measurable (X.X s) := (X.adapted s).mono (𝓕.le s) le_rfl
  have hYm (s : ℝ≥0) : Measurable (Y s) := (measurable_const.add (hXm s)).sub (hDm s)
  intro n i
  let W : Set Ω := {ω | u n i < θ ω}
  have hW : MeasurableSet W := by
    simpa only [W, WithTop.coe_lt_coe] using
      (measurableSet_lt measurable_const hθm :
        MeasurableSet {ω | ((u n i : ℝ≥0) : WithTop ℝ≥0) < θ ω})
  let a : Ω → ℝ := fun ω =>
    E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
      E (u n i)*f (Y (u n i) ω)
  let b : Ω → ℝ := fun ω =>
    (T/((n : ℝ)+1))*E (u n i)*r (clip (Y (u n i) ω))
  have ha : Measurable a :=
    (measurable_const.mul (hf.measurable.comp
      ((measurable_const.add (hXm _)).sub (hDm _)))).sub
      (measurable_const.mul (hf.measurable.comp (hYm _)))
  have hb : Measurable b := measurable_const.mul (hrc'.measurable.comp (hYm _))
  have hai : Integrable a P := by
    refine (integrable_const (μ := P) (|E (u n (i+1))| *M + |E (u n i)| *M)).mono'
      ha.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    change ‖a ω‖ ≤ _
    dsimp [a]
    calc
      _ ≤ |E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω)| +
          |E (u n i)*f (Y (u n i) ω)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        gcongr <;> apply hbound
  have hbi : Integrable b P := by
    refine (integrable_const (μ := P) (|(T/((n : ℝ)+1))*E (u n i)| *L)).mono'
      hb.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    change ‖b ω‖ ≤ _
    dsimp [b]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hL _ (hclip (Y (u n i) ω))) (abs_nonneg _)
  refine ⟨?_, ?_⟩
  · exact hai.indicator hW
  · apply (hbi.indicator hW).congr
    apply Filter.Eventually.of_forall
    intro ω
    by_cases h : u n i < θ ω
    · have hmem := hprefix ω _ h
      simp only [Set.indicator_of_mem (show ω ∈ W from h), B, if_pos h,
        b, r, clip, min_eq_right hmem.2, max_eq_right hmem.1, E, Y]
    · simp only [Set.indicator_of_notMem (show ω ∉ W from h), B, if_neg h]

private theorem unsigned_masked_cell_bias_bound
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω-rightLimit D t ω
    let A : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
        E (u n i)*f (Y (u n i) ω) else 0
    let B : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      (T/((n : ℝ)+1))*E (u n i)*(X.generator g (Y (u n i) ω)-q*g (Y (u n i) ω))
      else 0
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1),
      |(∫ ω, A n i ω ∂P)-(∫ ω, B n i ω ∂P)| ≤ T/((n : ℝ)+1)*ε := by
  classical
  intro f u E Y A B ε hε
  letI : IsProbabilityMeasure P := X.isProbability
  by_cases hT0 : T = 0
  · subst T
    apply Eventually.of_forall
    intro n i hi
    simp [u,A,B,E,Y]
  have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  let d : ℕ → ℝ := fun n => T / ((n : ℝ)+1)
  have hdpos (n : ℕ) : 0 < d n := div_pos hTp (by positivity)
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa [d,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hdlim' : Tendsto d atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdlim, Eventually.of_forall hdpos⟩
  have hU := avram_locmoll_uniform_capped_transition_generator X hX hBV q hq
    δ R hδ (hδx.trans hxR) g hg hZero ε hε
  have hUn := hdlim'.eventually hU
  obtain ⟨hf,M,K,hM,hK,hbound,hLip⟩ :=
    avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  let r : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc (y : ℝ) : clip y ∈ Icc δ R :=
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hrc : ContinuousOn r (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hrc' : Continuous (r ∘ clip) :=
    hrc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL δ ⟨le_rfl,(hδx.trans hxR).le⟩)
  have hI := unsigned_masked_cell_integrable X hX hBV q hq C hC x hx hxc
    D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  filter_upwards [hUn] with n hn
  intro i hi
  let s := u n i
  let t := u n (i+1)
  have htime (j : ℕ) : (u n j : ℝ) = (j : ℝ)*d n := by
    simp [u,d,Real.coe_toNNReal _ hT,mul_div_assoc]
  have htime' : (t : ℝ) = (s : ℝ)+d n := by
    dsimp [s,t]
    rw [htime,htime,Nat.cast_add,Nat.cast_one]
    ring
  have hst : s ≤ t := NNReal.coe_le_coe.mp (by linarith [hdpos n,htime'])
  have hdt : t-s = (d n).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hst,Real.coe_toNNReal _ (hdpos n).le]
    linarith
  have hEt : E t = E s * Real.exp (-(q*d n)) := by
    dsimp [E]
    rw [← Real.exp_add,htime']
    congr 1
    ring
  have hEs : 0 ≤ E s := Real.exp_nonneg _
  have hEs1 : E s ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (by positivity)))
  let W : Set Ω := {ω | s < θ ω}
  have hW : MeasurableSet[𝓕.rightCont s] W := by
    have hm := hstop s
    simpa only [W,Set.compl_setOf,not_le,WithTop.coe_lt_coe] using hm.compl
  have hY : Measurable[𝓕.rightCont s] (Y s) :=
    (postPaymentReserve_cadlag_adapted X x D hD.1.1).2.2 s
  let F : ℝ → ℝ → ℝ := fun y z =>
    E s * (Real.exp (-(q*d n))*f (y+z) - f y - d n*r (clip y))
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    apply Continuous.measurable
    exact continuous_const.mul ((continuous_const.mul
      (hf.comp (continuous_fst.add continuous_snd))).sub (hf.comp continuous_fst) |>.sub
        (continuous_const.mul (hrc'.comp continuous_fst)))
  have hFB (y z : ℝ) : |F y z| ≤
      |E s| *(|Real.exp (-(q*d n))| *M+M+|d n| *L) := by
    dsimp [F]
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ |Real.exp (-(q*d n))*f (y+z)-f y| + |d n*r (clip y)| := abs_sub _ _
      _ ≤ (|Real.exp (-(q*d n))*f (y+z)|+|f y|)+|d n*r (clip y)| := by
        gcongr
        exact abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        gcongr
        · exact hbound _
        · exact hbound _
        · simpa only [Real.norm_eq_abs] using hL _ (hc y)
  have hB (ω : Ω) (hω : ω ∈ W) :
      |∫ ω', F (Y s ω) (X.X (t-s) ω') ∂P| ≤ d n * ε := by
    have hy : Y s ω ∈ Icc δ R := hprefix ω s hω
    have hclip : clip (Y s ω) = Y s ω := by
      simp [clip,min_eq_right hy.2,max_eq_right hy.1]
    have hfg : f (Y s ω) = g (Y s ω) := by
      dsimp [f]
      rw [min_eq_left (by linarith [hy.2])]
    have hXm : Measurable (X.X (t-s)) := (X.adapted _).mono (𝓕.le _) le_rfl
    have hfi : Integrable (fun ω' => f (Y s ω+X.X (t-s) ω')) P :=
      (integrable_const (μ := P) M).mono'
        (hf.measurable.comp (measurable_const.add hXm)).aestronglyMeasurable
        (Eventually.of_forall (fun ω' => by simpa only [Real.norm_eq_abs] using hbound _))
    dsimp [F]
    rw [integral_const_mul]
    have hf1 : Integrable (fun a => Real.exp (-(q*d n))*f (Y s ω+X.X (t-s) a)) P :=
      hfi.const_mul _
    have hf2 : Integrable (fun a => Real.exp (-(q*d n))*f (Y s ω+X.X (t-s) a) -
        f (Y s ω)) P := hf1.sub (integrable_const _)
    rw [integral_sub hf2 (integrable_const (d n*r (clip (Y s ω)))),
      integral_sub hf1 (integrable_const (f (Y s ω))), integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul, hclip, hfg, abs_mul,abs_of_nonneg hEs]
    rw [hdt]
    have h := hn (Y s ω) hy
    change |Real.exp (-(q*d n))*(∫ ω', f (Y s ω+X.X (d n).toNNReal ω') ∂P) -
      g (Y s ω) - d n*r (Y s ω)| ≤ d n*ε at h
    exact (mul_le_mul_of_nonneg_left h hEs).trans
      (by simpa using mul_le_mul_of_nonneg_right hEs1 (mul_nonneg (hdpos n).le hε.le))
  have hbound' := avram_locmoll_predictable_masked_kernel_bias X s t hst (Y s) hY W hW
    F hF _ (d n*ε) hFB (mul_nonneg (hdpos n).le hε.le) hB
  rw [← integral_sub (hI n i).1 (hI n i).2]
  have heq : (fun ω => A n i ω-B n i ω) =
      fun ω => W.indicator (fun ω' => F (Y s ω') (X.X t ω'-X.X s ω')) ω := by
    funext ω
    by_cases h : ω ∈ W
    · have h' : s < θ ω := h
      change (if s < θ ω then E t*f (x+X.X t ω-rightLimit D s ω) -
        E s*f (Y s ω) else 0) - (if s < θ ω then d n*E s*r (Y s ω) else 0) =
        W.indicator (fun ω' => F (Y s ω') (X.X t ω'-X.X s ω')) ω
      rw [if_pos h',if_pos h',Set.indicator_of_mem h]
      have hc' : clip (Y s ω) = Y s ω := by
        have hy : Y s ω ∈ Icc δ R := hprefix ω s h'
        simp [clip,min_eq_right hy.2,max_eq_right hy.1]
      dsimp [F]
      rw [hc',hEt]
      have hstate : Y s ω + (X.X t ω-X.X s ω) =
          x+X.X t ω-rightLimit D s ω := by dsimp [Y]; ring
      rw [hstate]
      ring
    · have h' : ¬ s < θ ω := h
      change (if s < θ ω then _ else 0) - (if s < θ ω then _ else 0) =
        W.indicator (fun ω' => F (Y s ω') (X.X t ω'-X.X s ω')) ω
      simp [h',Set.indicator_of_notMem h]
  rw [heq]
  exact hbound'

private theorem unsigned_masked_generator_bias_vanish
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Raw : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        E (u (i+1)) * f (x + X.X (u (i+1)) ω - rightLimit D (u i) ω) -
          E (u i) * f (Y (u i)) else 0
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    Tendsto (fun n => (∫ ω, Raw n ω ∂P) - (∫ ω, Drift n ω ∂P)) atTop (𝓝 0) := by 
  intro f Raw Drift
  classical
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω-rightLimit D t ω
  let A : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
    E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
      E (u n i)*f (Y (u n i) ω) else 0
  let B : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
    (T/((n : ℝ)+1))*E (u n i)*(X.generator g (Y (u n i) ω)-q*g (Y (u n i) ω))
    else 0
  have hi := unsigned_masked_cell_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hb := unsigned_masked_cell_bias_bound X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have h := avram_locmoll_uniform_cell_bias_sum T hT
    (fun n i => ∫ ω, A n i ω ∂P) (fun n i => ∫ ω, B n i ω ∂P) hb
  have hA (n : ℕ) : (∫ ω, Raw n ω ∂P) = ∑ i ∈ Finset.range (n+1), ∫ ω, A n i ω ∂P :=
    integral_finset_sum _ (fun i _ => (hi n i).1)
  have hB (n : ℕ) : (∫ ω, Drift n ω ∂P) = ∑ i ∈ Finset.range (n+1), ∫ ω, B n i ω ∂P :=
    integral_finset_sum _ (fun i _ => (hi n i).2)
  simpa only [hA,hB] using h

private theorem unsigned_generator_quadrature_path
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n ω, |Drift n ω| ≤ B) ∧
      (∀ ω, Tendsto (fun n => Drift n ω) atTop (𝓝 (G ω))) := by 
  intro G Drift
  classical
  let f : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc : ∀ y, clip y ∈ Icc δ R := fun y =>
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hfc : ContinuousOn f (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hfclip : Continuous (f ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hfc.norm).bddAbove
  let B := max K 0
  let F : ℝ≥0 → ℝ → ℝ := fun s y => Real.exp (-(q*(s : ℝ)))*f (clip y)
  have hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2) := by
    exact (Real.continuous_exp.comp ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).neg)).mul
      (hfclip.comp continuous_snd)
  have hb (s : ℝ≥0) (y : ℝ) : |F s y| ≤ B := by
    dsimp [F]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le s.2))
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans ((hK ⟨clip y,hc y,rfl⟩).trans (le_max_left _ _))
  let Y : Ω → ℝ≥0 → ℝ := fun ω s => x+X.X s ω-rightLimit D s ω
  have hY (ω : Ω) (s : ℝ≥0) (hs : 0 < s) : Tendsto (Y ω) (𝓝[<] s) (𝓝 (Function.leftLim (Y ω) s)) := by
    obtain ⟨l,hl⟩ := (postPaymentReserve_cadlag_adapted X x D hD.1.1).2.1 ω s hs
    letI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
    rw [leftLim_eq_of_tendsto hl]
    exact hl
  have hclip (y : ℝ) (hy : y ∈ Icc δ R) : clip y = y := by
    simp only [clip,min_eq_right hy.2,max_eq_right hy.1]
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let Q : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0)
  have hQ (n : ℕ) (ω : Ω) : Q n ω = Drift n ω := by
    apply Finset.sum_congr rfl
    intro i hi
    change ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0) =
      (if u n i < θ ω then (T/((n : ℝ)+1))*Real.exp (-(q*(u n i : ℝ)))*(X.generator g (Y ω (u n i))-q*g (Y ω (u n i))) else 0)
    by_cases hm : u n i < θ ω
    · simp only [if_pos hm,Real.coe_toNNReal _ hT,F,hclip _ (hprefix ω _ hm),Y,f]
      ring
    · simp only [if_neg hm,mul_zero]
  have hG (ω : Ω) : (∫ t in Ioc (0 : ℝ) (θ ω : ℝ), F t.toNNReal (Function.leftLim (Y ω) t.toNNReal)) = G ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 := Real.toNNReal_pos.mpr ht.1
    have htθ : t.toNNReal ≤ θ ω := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2
    have hb' := (avram_locmoll_band_left_limit_cap X x C D hD δ R θ hprefix ω t.toNNReal ht0 htθ).1
    simp only [F,hclip _ hb',Real.coe_toNNReal _ ht.1.le,Y,f]
  have hpath (ω : Ω) := avram_locmoll_uniform_left_quadrature T.toNNReal (θ ω) (hθle ω)
    (Y ω) (hY ω) F hF B (le_max_right _ _) (fun s _ => hb s (Y ω s))
  refine ⟨(T.toNNReal : ℝ)*B,by positivity,fun n ω => ?_,fun ω => ?_⟩
  · rw [← hQ n ω]; exact (hpath ω).1 n
  · convert (hpath ω).2 using 1
    · funext n; exact (hQ n ω).symm
    · rw [hG ω]

private theorem unsigned_generator_quadrature_measurable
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    ∀ n, AEStronglyMeasurable (Drift n) P := by 
  intro G Drift
  classical
  haveI : IsProbabilityMeasure P := X.isProbability
  let f : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc : ∀ y, clip y ∈ Icc δ R := fun y =>
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hfc : ContinuousOn f (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hfclip : Continuous (f ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  let F : ℝ≥0 → ℝ → ℝ := fun s y => Real.exp (-(q*(s : ℝ)))*f (clip y)
  have hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2) := by
    exact (Real.continuous_exp.comp ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).neg)).mul
      (hfclip.comp continuous_snd)
  let Y : Ω → ℝ≥0 → ℝ := fun ω s => x+X.X s ω-rightLimit D s ω
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let Q : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0)
  have hQ (n : ℕ) (ω : Ω) : Q n ω = Drift n ω := by
    apply Finset.sum_congr rfl
    intro i hi
    change ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0) =
      (if u n i < θ ω then (T/((n : ℝ)+1))*Real.exp (-(q*(u n i : ℝ)))*(X.generator g (Y ω (u n i))-q*g (Y ω (u n i))) else 0)
    by_cases hm : u n i < θ ω
    · simp only [if_pos hm,Real.coe_toNNReal _ hT,F,clip,min_eq_right (hprefix ω _ hm).2,max_eq_right (hprefix ω _ hm).1,Y,f]
      ring
    · simp only [if_neg hm,mul_zero]
  have hθm : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hYm (s : ℝ≥0) : Measurable (fun ω => Y ω s) :=
    ((postPaymentReserve_cadlag_adapted X x D hD.1.1).2.2 s).mono (𝓕.rightCont.le s) le_rfl
  have hm : ∀ n, AEStronglyMeasurable (Q n) P := by
    intro n
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i hi
    apply measurable_const.mul
    apply Measurable.ite
    · simpa only [WithTop.coe_lt_coe] using
        (measurableSet_lt measurable_const hθm : MeasurableSet {ω | ((u n i : ℝ≥0) : WithTop ℝ≥0) < θ ω})
    · exact hF.measurable.comp (measurable_const.prodMk (hYm _))
    · exact measurable_const
  intro n
  apply (hm n).congr
  exact Filter.Eventually.of_forall (hQ n)

private theorem unsigned_masked_generator_quadrature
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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    Tendsto (fun n => ∫ ω, Drift n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by 
  intro G Drift
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨B,hB,hd,hl⟩ := unsigned_generator_quadrature_path X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hm := unsigned_generator_quadrature_measurable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω => B) hm (integrable_const B)
    (fun n => Filter.Eventually.of_forall (hd n)) (Filter.Eventually.of_forall hl)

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
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    Tendsto (fun n => ∫ ω, Source n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by 
  dsimp only
  have hc := unsigned_capped_cross_expectation_vanish X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hb := unsigned_masked_generator_bias_vanish X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hd := unsigned_masked_generator_quadrature X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have h := hc.add (hb.add hd)
  simpa only [sub_add_cancel,zero_add] using h
