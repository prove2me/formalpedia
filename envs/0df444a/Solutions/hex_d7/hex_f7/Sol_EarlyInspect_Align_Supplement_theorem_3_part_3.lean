-- Prove2me | solution 1 for EarlyInspect.Align.Supplement.theorem_3_part_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:47.877285+00:00
-- url     : https://prove2.me/submissions/1b16651a-9ecd-4c74-93f7-c2cbb095a2b3

import Mathlib
import Definitions.hex_1c.hex_16.Def_InventoryControl_newsboy
import Definitions.hex_cb.hex_0b.Def_EarlyInspect_Align_Model

open EarlyInspect
open EarlyInspect.Align

theorem solution (μ σ M t I : ℝ) (hσ : 0 < σ) (ht : 0 < t) (ht1 : t < 1) (hI : 0 ≤ I)
    (hM₁ : Real.exp (-(1 / 2) * ((μ / σ) ^ 2 * (1 - t))) * Real.sqrt t * σ / (μ / σ) < M)
    (hM₂ : M < Φ (-(μ / σ)) / φ (-(μ / σ) * Real.sqrt t) * Real.sqrt t * σ) :
    {z : ℝ | omega μ σ M t z = 0}.encard ≤ 2 ∧
      (argminFrom (agentCost μ σ M t) I).Nonempty ∧
      ∀ S ∈ argminFrom (agentCost μ σ M t) I,
        omega μ σ M t ((S - μ) / σ) = 0 ∨ S = I := by
          open MeasureTheory ProbabilityTheory InventoryControl in
          · have hA : (∀ x, HasDerivAt Φ (φ x) x) ∧ (∀ x, HasDerivAt φ (-x * φ x) x) ∧
                (∀ z, z * φ z * Φ z + φ z ^ 2 < Φ z ^ 2) := by
              have hφ : ∀ x, φ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2) * x ^ 2) := by
                intro x; rw [φ, gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]; ring_nf
              have hφfun : φ = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2) * x ^ 2) := funext hφ
              have hφc : Continuous φ := by rw [hφfun]; fun_prop
              have hφpos : ∀ x, 0 < φ x := fun x => gaussianPDFReal_pos _ _ _ one_ne_zero
              have hφ' : ∀ x, HasDerivAt φ (-x * φ x) x := by
                intro x
                rw [hφfun]
                have := (((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
                refine this.congr_deriv ?_
                norm_num; ring
              have hφint : Integrable φ := integrable_gaussianPDFReal 0 1
              have hΦint : ∀ x, Φ x = ∫ y in Set.Iic x, φ y := by
                intro x
                rw [Φ, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
                  ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
                    (fun _ _ => gaussianPDFReal_nonneg _ _ _))]
                rfl
              have hΦpos : ∀ x, 0 < Φ x := by
                intro x
                have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
                  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
                rw [Φ, cdf_eq_real]
                refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
                exact (Measure.measure_Iio_pos _ x).trans_le (measure_mono Set.Iio_subset_Iic_self)
              have hΦ' : ∀ x, HasDerivAt Φ (φ x) x := by
                intro x
                have hsplit : Φ = fun u => (∫ y in Set.Iic 0, φ y) + ∫ y in (0:ℝ)..u, φ y := by
                  funext u
                  rw [hΦint u, ← intervalIntegral.integral_Iic_sub_Iic hφint.integrableOn hφint.integrableOn]
                  ring
                rw [hsplit]
                exact (intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable _ _)
                  (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt).const_add _
              have hΦtend : Filter.Tendsto Φ Filter.atBot (nhds 0) := tendsto_cdf_atBot _
              have hx2 : Filter.Tendsto (fun x : ℝ => x ^ 2 * φ x) Filter.atBot (nhds 0) := by
                have h1 : Filter.Tendsto (fun x : ℝ => (1/2) * x ^ 2) Filter.atBot Filter.atTop := by
                  apply Filter.Tendsto.const_mul_atTop (by norm_num)
                  exact (Filter.tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp Filter.tendsto_neg_atBot_atTop
                    |>.congr (fun x => by simp)
                have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
                have h3 := (h2.const_mul (2 * (Real.sqrt (2 * Real.pi))⁻¹))
                simp only [mul_zero] at h3
                refine h3.congr (fun x => ?_)
                simp only [Function.comp, hφ]; ring_nf
              have hx1 : Filter.Tendsto (fun x : ℝ => x * φ x) Filter.atBot (nhds 0) := by
                have := hx2.mul tendsto_inv_atBot_zero
                rw [zero_mul] at this
                refine this.congr' ?_
                filter_upwards [Filter.eventually_lt_atBot (0:ℝ)] with x hx
                field_simp
              have hφtend : Filter.Tendsto φ Filter.atBot (nhds 0) := by
                have h1 : Filter.Tendsto (fun x : ℝ => -(1/2) * x ^ 2) Filter.atBot Filter.atBot := by
                  apply Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
                  exact (Filter.tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp Filter.tendsto_neg_atBot_atTop
                    |>.congr (fun x => by simp)
                have h3 := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
                simp only [mul_zero] at h3
                exact h3.congr (fun x => by simp [Function.comp, hφ])
              have hint1 : Integrable (fun x => x * φ x) := by
                have := (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
                refine this.congr (Filter.Eventually.of_forall fun x => ?_)
                simp only [hφ]; ring
              have hint2 : Integrable (fun x => x ^ 2 * φ x) := by
                have := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := 2) (by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
                refine this.congr (Filter.Eventually.of_forall fun x => ?_)
                simp only [hφ]
                have : x ^ (2:ℝ) = x ^ 2 := by norm_cast
                rw [this]; ring
              have hI1 : ∀ z, ∫ x in Set.Iic z, x * φ x = -φ z := by
                intro z
                have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -φ x) (f' := fun x => x * φ x) (a := z)
                  (m := 0) hφc.neg.continuousWithinAt
                  (fun x _ => (hφ' x).neg.congr_deriv (by ring)) hint1.integrableOn (by simpa using hφtend.neg)
                simpa using this
              have hI2 : ∀ z, ∫ x in Set.Iic z, x ^ 2 * φ x = Φ z - z * φ z := by
                intro z
                have hd : ∀ x, HasDerivAt (fun x => Φ x - x * φ x) (x ^ 2 * φ x) x := fun x =>
                  ((hΦ' x).sub ((hasDerivAt_id x).mul (hφ' x))).congr_deriv (by simp; ring)
                have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => Φ x - x * φ x)
                  (f' := fun x => x ^ 2 * φ x) (a := z)
                  (m := 0) (hd z).continuousAt.continuousWithinAt
                  (fun x _ => hd x) hint2.integrableOn (by simpa using hΦtend.sub hx1)
                simpa using this
              refine ⟨hΦ', hφ', fun z => ?_⟩
              set A := Φ z with hA
              set B := φ z with hB
              have hApos : 0 < A := hΦpos z
              have hfun : (fun x => (x * A + B) ^ 2 * φ x) =
                  fun x => A ^ 2 * (x ^ 2 * φ x) + (2 * A * B) * (x * φ x) + B ^ 2 * φ x := by
                funext x; ring
              have hgint : Integrable (fun x => (x * A + B) ^ 2 * φ x) := by
                rw [hfun]; exact ((hint2.const_mul _).add (hint1.const_mul _)).add (hφint.const_mul _)
              have hEq : ∫ x in Set.Iic z, (x * A + B) ^ 2 * φ x
                  = A ^ 2 * (A - z * B) + 2 * A * B * (-B) + B ^ 2 * A := by
                have i1 : IntegrableOn (fun x => A ^ 2 * (x ^ 2 * φ x)) (Set.Iic z) :=
                  (hint2.const_mul _).integrableOn
                have i2 : IntegrableOn (fun x => 2 * A * B * (x * φ x)) (Set.Iic z) :=
                  (hint1.const_mul _).integrableOn
                have i3 : IntegrableOn (fun x => B ^ 2 * φ x) (Set.Iic z) :=
                  (hφint.const_mul _).integrableOn
                have i12 : IntegrableOn (fun x => A ^ 2 * (x ^ 2 * φ x) + 2 * A * B * (x * φ x)) (Set.Iic z) :=
                  i1.add i2
                rw [hfun, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
                  integral_const_mul, hI2, hI1, ← hΦint]
              have hpos : 0 < ∫ x in Set.Iic z, (x * A + B) ^ 2 * φ x := by
                rw [setIntegral_pos_iff_support_of_nonneg_ae
                  (ae_of_all _ (fun x => mul_nonneg (sq_nonneg _) (hφpos x).le)) hgint.integrableOn]
                set m := min z (-B / A)
                have hsub : Set.Ioo (m - 1) m ⊆ Function.support (fun x => (x * A + B) ^ 2 * φ x) ∩ Set.Iic z := by
                  intro x hx
                  have hxm : x < m := hx.2
                  have h1 : x < z := lt_of_lt_of_le hxm (min_le_left _ _)
                  have h2 : x < -B / A := lt_of_lt_of_le hxm (min_le_right _ _)
                  rw [lt_div_iff₀ hApos] at h2
                  refine ⟨?_, h1.le⟩
                  simp only [Function.mem_support]
                  have : x * A + B ≠ 0 := by intro h; linarith
                  exact mul_ne_zero (pow_ne_zero _ this) (hφpos x).ne'
                refine lt_of_lt_of_le ?_ (measure_mono hsub)
                simp
              rw [hEq] at hpos
              by_contra h
              push Not at h
              have : A * (A ^ 2 - z * B * A - B ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hApos.le (by linarith)
              nlinarith
            obtain ⟨hΦd, hφd, hmills⟩ := hA
            have hB : (∀ S, HasDerivAt (agentCost μ σ M t) (omega μ σ M t ((S - μ) / σ)) S) ∧
              (∀ S, S - μ ≤ ∫ x, max (S - x) 0 ∂(newsboyDemand μ σ)) ∧
              (∀ S, 0 ≤ (newsboyDemand (t*μ) (Real.sqrt t * σ)).real (Set.Ici S) ∧
                (newsboyDemand (t*μ) (Real.sqrt t * σ)).real (Set.Ici S) ≤ 1) := by
              have hcdf : ∀ (m s : ℝ), 0 < s → ∀ S,
                  (gaussianReal m (Real.toNNReal (s^2))).real (Set.Iic S) = Φ ((S - m)/s) := by
                intro m s hs S
                have hmap : gaussianReal m (Real.toNNReal (s^2))
                    = Measure.map (fun x => s * x + m) (gaussianReal 0 1) := by
                  rw [show (fun x => s*x+m) = (fun x => x + m) ∘ (fun x => s*x) from rfl,
                    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
                    gaussianReal_map_add_const]
                  congr 1
                  · ring
                  · ext; simp [Real.coe_toNNReal _ (sq_nonneg s)]
                rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
                have : (fun x => s * x + m) ⁻¹' Set.Iic S = Set.Iic ((S - m)/s) := by
                  ext x; simp only [Set.mem_preimage, Set.mem_Iic]; rw [le_div_iff₀ hs]
                  constructor <;> intro h <;> linarith
                rw [this, Φ, cdf_eq_real]
              have hnz : ∀ s : ℝ, 0 < s → Real.toNNReal (s^2) ≠ 0 := by
                intro s hs h
                rw [Real.toNNReal_eq_zero] at h
                nlinarith [sq_pos_of_pos hs]
              set N := gaussianReal μ (Real.toNNReal (σ^2)) with hN
              have hNd : newsboyDemand μ σ = N := rfl
              haveI : NullSingletonClass N := nullSingletonClass_gaussianReal (hnz σ hσ)
              have hid : Integrable (fun x : ℝ => x) N :=
                memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := μ) (v := Real.toNNReal (σ^2)) 1)
              have hint : ∀ S, Integrable (fun x => max (S - x) 0) N := fun S =>
                ((integrable_const S).sub hid).pos_part
              have hG : ∀ S₀, HasDerivAt (fun S => ∫ x, max (S - x) 0 ∂N) (Φ ((S₀ - μ)/σ)) S₀ := by
                intro S₀
                have hne : ∀ᵐ a ∂N, a ≠ S₀ := by
                  rw [ae_iff]; simp
                have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := N) (𝕜 := ℝ)
                  (F := fun S x => max (S - x) 0) (x₀ := S₀) (s := Set.univ)
                  (F' := (Set.Iio S₀).indicator 1) (bound := fun _ => 1) Filter.univ_mem
                  (Filter.Eventually.of_forall (fun S => (by fun_prop : Continuous fun x : ℝ => max (S - x) 0).aestronglyMeasurable))
                  (hint S₀)
                  ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
                  (Filter.Eventually.of_forall (fun a => by
                    apply LipschitzWith.lipschitzOnWith
                    apply LipschitzWith.of_dist_le_mul
                    intro x y
                    have h11 : ((Real.nnabs 1 : NNReal) : ℝ) = 1 := by simp
                    rw [h11, one_mul, Real.dist_eq, Real.dist_eq]
                    rcases le_total 0 (x - a) with h1 | h1 <;> rcases le_total 0 (y - a) with h2 | h2 <;>
                      simp only [max_eq_left, max_eq_right, h1, h2] <;>
                      rw [abs_le] <;> constructor <;>
                      cases abs_cases (x - y) <;> linarith))
                  (integrable_const _)
                  (hne.mono fun a ha => by
                    rcases lt_or_gt_of_ne ha with h | h
                    · have : HasDerivAt (fun S => S - a) 1 S₀ := (hasDerivAt_id S₀).sub_const a
                      simp only [Set.indicator_of_mem (Set.mem_Iio.mpr h), Pi.one_apply]
                      refine this.congr_of_eventuallyEq ?_
                      filter_upwards [lt_mem_nhds h] with x hx
                      simp [max_eq_left (by linarith : (0:ℝ) ≤ x - a)]
                    · simp only [Set.indicator_of_notMem (by simpa using h.le : a ∉ Set.Iio S₀)]
                      refine (hasDerivAt_const S₀ (0:ℝ)).congr_of_eventuallyEq ?_
                      filter_upwards [gt_mem_nhds h] with x hx
                      simp [max_eq_right (by linarith : x - a ≤ 0)])
                have h2 := key.2
                rw [integral_indicator_one measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic, hN, hcdf μ σ hσ] at h2
                exact h2
              have hst : 0 < Real.sqrt t * σ := mul_pos (Real.sqrt_pos.mpr ht) hσ
              set N2 := gaussianReal (t*μ) (Real.toNNReal ((Real.sqrt t * σ)^2)) with hN2
              have hN2d : newsboyDemand (t*μ) (Real.sqrt t * σ) = N2 := rfl
              haveI : NullSingletonClass N2 := nullSingletonClass_gaussianReal (hnz _ hst)
              have hP : ∀ S, N2.real (Set.Ici S) = 1 - Φ ((S - t*μ)/(Real.sqrt t * σ)) := by
                intro S
                rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
                  measureReal_congr Iio_ae_eq_Iic, hN2, hcdf _ _ hst]
              refine ⟨?_, ?_, ?_⟩
              · intro S
                have hA : HasDerivAt (fun S => (S - t*μ)/(Real.sqrt t * σ)) (1/(Real.sqrt t * σ)) S :=
                  ((hasDerivAt_id S).sub_const _).div_const _
                have hB := ((hΦd _).comp S hA).const_sub 1
                have hC := (hG S).add (hB.const_mul M)
                have hfun : agentCost μ σ M t = fun S => (∫ x, max (S - x) 0 ∂N) +
                    M * (1 - (Φ ∘ fun S => (S - t*μ)/(Real.sqrt t * σ)) S) := by
                  funext S; unfold agentCost; rw [hNd, hN2d, hP]; rfl
                rw [hfun]
                refine hC.congr_deriv ?_
                unfold omega
                have harg : (μ / σ * (1 - t) + (S - μ) / σ) / Real.sqrt t = (S - t*μ)/(Real.sqrt t * σ) := by
                  have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
                  field_simp; ring
                rw [harg]; field_simp; ring
              · intro S
                rw [hNd]
                calc S - μ = ∫ x, (S - x) ∂N := by
                      rw [integral_sub (integrable_const S) hid, integral_const, hN, integral_id_gaussianReal]
                      simp
                  _ ≤ _ := integral_mono ((integrable_const S).sub hid) (hint S) (fun x => le_max_left _ _)
              · intro S
                rw [hN2d]
                exact ⟨measureReal_nonneg, measureReal_le_one⟩
            obtain ⟨hderiv, hjensen, hprob⟩ := hB
            have hΦpos : ∀ x, 0 < Φ x := by
              intro x
              have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
                (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
              rw [Φ, cdf_eq_real]
              refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
              exact (Measure.measure_Iio_pos _ x).trans_le (measure_mono Set.Iio_subset_Iic_self)
            have hφpos : ∀ x, 0 < φ x := fun x => gaussianPDFReal_pos _ _ _ one_ne_zero
            have hφform : ∀ x, φ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
              intro x
              simp [φ, gaussianPDFReal_def]
            have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
            have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            -- Part 1: at most two zeros
            have part1 : {z : ℝ | omega μ σ M t z = 0}.encard ≤ 2 := by
              by_cases hM : M ≤ 0
              · have : {z : ℝ | omega μ σ M t z = 0} = ∅ := by
                  ext z
                  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                  intro h
                  unfold omega at h
                  have h1 := hΦpos z
                  have h2 := hφpos ((μ / σ * (1 - t) + z) / Real.sqrt t)
                  have h3 : M / (Real.sqrt t * σ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hM (by positivity)
                  nlinarith
                rw [this]; simp
              · push_neg at hM
                set a := μ / σ * (1 - t) with ha
                set c := M / (Real.sqrt t * σ) with hc
                have hcpos : 0 < c := by positivity
                set F : ℝ → ℝ := fun z => Real.log (Φ z) + (a + z) ^ 2 / (2 * t) with hF
                set U : ℝ → ℝ := fun z => φ z / Φ z + (a + z) / t with hU
                have hFd : ∀ z, HasDerivAt F (U z) z := by
                  intro z
                  have h1 := (hΦd z).log (hΦpos z).ne'
                  have h2 : HasDerivAt (fun z => (a + z) ^ 2 / (2 * t)) ((a + z) / t) z := by
                    have := (((hasDerivAt_id z).const_add a).pow 2).div_const (2 * t)
                    exact this.congr_deriv (by simp; field_simp)
                  exact h1.add h2
                have hUd : ∀ z, HasDerivAt U ((-z * φ z * Φ z - φ z * φ z) / Φ z ^ 2 + 1 / t) z := by
                  intro z
                  have h1 := (hφd z).div (hΦd z) (hΦpos z).ne'
                  have h2 : HasDerivAt (fun z => (a + z) / t) (1 / t) z := by
                    have := ((hasDerivAt_id z).const_add a).div_const t
                    simpa using this
                  exact (h1.add h2).congr_deriv (by ring)
                have hUpos : ∀ z, 0 < (-z * φ z * Φ z - φ z * φ z) / Φ z ^ 2 + 1 / t := by
                  intro z
                  have hm := hmills z
                  have hp := hΦpos z
                  have key : t * (z * φ z * Φ z + φ z ^ 2) < Φ z ^ 2 := by
                    rcases le_or_gt (z * φ z * Φ z + φ z ^ 2) 0 with h | h
                    · nlinarith
                    · nlinarith
                  rw [div_add_div _ _ (by positivity) ht.ne', lt_div_iff₀ (by positivity)]
                  nlinarith
                have hUmono : StrictMono U := by
                  apply strictMono_of_deriv_pos
                  intro z
                  rw [(hUd z).deriv]
                  exact hUpos z
                have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun z => (hFd z).continuousAt
                have hzero : ∀ z, omega μ σ M t z = 0 →
                    F z = Real.log c + Real.log ((Real.sqrt (2 * Real.pi))⁻¹) := by
                  intro z hz
                  unfold omega at hz
                  rw [← ha, ← hc] at hz
                  have hΦeq : Φ z = c * φ ((a + z) / Real.sqrt t) := by linarith
                  simp only [hF]
                  rw [hΦeq, hφform, Real.log_mul hcpos.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp]
                  rw [div_pow, hsq]
                  field_simp
                  ring
                have H : ∀ x y z, omega μ σ M t x = 0 → omega μ σ M t y = 0 → omega μ σ M t z = 0 →
                    x < y → y < z → False := by
                  intro x y z hx hy hz hxy hyz
                  obtain ⟨ξ1, hξ1, hU1⟩ := exists_hasDerivAt_eq_zero hxy hFcont.continuousOn
                    (by rw [hzero x hx, hzero y hy]) (fun w _ => hFd w)
                  obtain ⟨ξ2, hξ2, hU2⟩ := exists_hasDerivAt_eq_zero hyz hFcont.continuousOn
                    (by rw [hzero y hy, hzero z hz]) (fun w _ => hFd w)
                  have := hUmono (hξ1.2.trans hξ2.1)
                  rw [hU1, hU2] at this
                  exact lt_irrefl _ this
                by_contra hcon
                push_neg at hcon
                obtain ⟨s, hs, hs3⟩ := Set.exists_subset_encard_eq (show (3 : ℕ∞) ≤ _ from by
                  exact Order.add_one_le_of_lt hcon)
                obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp hs3
                have hx : omega μ σ M t x = 0 := hs (by simp)
                have hy : omega μ σ M t y = 0 := hs (by simp)
                have hz : omega μ σ M t z = 0 := hs (by simp)
                rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
                  rcases lt_or_gt_of_ne hyz with h3 | h3
                all_goals first
                  | exact H x y z hx hy hz (by linarith) (by linarith)
                  | exact H x z y hx hz hy (by linarith) (by linarith)
                  | exact H y x z hy hx hz (by linarith) (by linarith)
                  | exact H y z x hy hz hx (by linarith) (by linarith)
                  | exact H z x y hz hx hy (by linarith) (by linarith)
                  | exact H z y x hz hy hx (by linarith) (by linarith)
            -- Part 2: existence
            set f := agentCost μ σ M t with hf
            have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hderiv z).continuousAt
            have hlow : ∀ S, S - μ - |M| ≤ f S := by
              intro S
              have h1 := hjensen S
              obtain ⟨h2, h3⟩ := hprob S
              have h4 : -|M| ≤ M * (newsboyDemand (t*μ) (Real.sqrt t * σ)).real (Set.Ici S) := by
                rcases le_or_gt 0 M with hM | hM
                · rw [abs_of_nonneg hM]; nlinarith
                · rw [abs_of_neg hM]; nlinarith
              simp only [hf, agentCost]
              linarith
            set R := max I (f I + μ + |M| + 1) with hR
            obtain ⟨S0, hS0, hmin⟩ := (isCompact_Icc (a := I) (b := R)).exists_isMinOn
              ⟨I, le_refl I, le_max_left _ _⟩ hfcont.continuousOn
            have part2 : S0 ∈ argminFrom f I := by
              refine ⟨hS0.1, fun S' hS' => ?_⟩
              rcases le_or_gt S' R with h | h
              · exact hmin ⟨hS', h⟩
              · have h1 := hlow S'
                have h2 : f S0 ≤ f I := hmin ⟨le_refl I, le_max_left _ _⟩
                have h3 : f I + μ + |M| + 1 ≤ R := le_max_right _ _
                linarith
            refine ⟨part1, ⟨S0, part2⟩, ?_⟩
            intro S hS
            rcases eq_or_lt_of_le hS.1 with h | h
            · exact Or.inr h.symm
            · left
              have hloc : IsLocalMin f S := by
                filter_upwards [Ioi_mem_nhds h] with S' hS'
                exact hS.2 S' (le_of_lt hS')
              exact hloc.hasDerivAt_eq_zero (hderiv S)
