-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:40.233994+00:00
-- url     : https://prove2.me/submissions/1866a845-b490-4640-85ec-a0bde1b62fa2

import Mathlib
import Definitions.hex_4d.hex_c9.Def_LargeBSP_Homog_Supplement_Mixture

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement
set_option maxHeartbeats 0

/-- Theorem 4, with the law of C Z at zero costs and the empty-bundle cutoff at t=0.
The ratio clause is conditional only on a positive limiting gain. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (κ ρ : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    (c : ℕ → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hZi : iIndepFun Z P)
    (hZlaw : ∀ i, Measure.map (Z i) P = ρ)
    (hρ0 : ρ (Set.Iio 0) = 0) (hρ1 : Integrable id ρ) (hρcont : Continuous (cdf ρ))
    (hκ0 : κ (Set.Iio 0) = 0) (hκ1 : Integrable id κ) (hc : CostRegime c κ) :
    (∀ x : ℝ, cdf (productLaw κ ρ) x = mixtureCdf κ ρ x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      TendstoInMeasure P (fun N ω => Vbar (fun i => c i * Z i ω) N t) atTop
        (fun _ => Vlim (productLaw κ ρ) t) ∧
      TendstoInMeasure P (fun N ω => cbar c (fun i => c i * Z i ω) N t) atTop
        (fun _ => mixtureCost κ ρ t)) ∧
    (∃ t : ℝ, MaxFraction (fun s => Vlim (productLaw κ ρ) s - mixtureCost κ ρ s) t) ∧
    (∀ t : ℝ, MaxFraction (fun s => Vlim (productLaw κ ρ) s - mixtureCost κ ρ s) t →
      0 < mixtureGain κ ρ t →
      Tendsto (fun N : ℕ => optProfit P (fun i ω => c i * Z i ω) c N /
        ((N : ℝ) * mixtureGain κ ρ t)) atTop (𝓝 1)) := by
          have hclause1 : ∀ x : ℝ, cdf (productLaw κ ρ) x = mixtureCdf κ ρ x := by
            have hmeas : Measurable (fun az : ℝ × ℝ => az.1 * az.2) := measurable_fst.mul measurable_snd
            have : IsProbabilityMeasure (productLaw κ ρ) := by
              unfold productLaw; exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
            intro x
            rw [cdf_eq_real, measureReal_def]
            have hset : MeasurableSet {az : ℝ × ℝ | az.1 * az.2 ≤ x} := measurableSet_le hmeas measurable_const
            have h1 : productLaw κ ρ (Set.Iic x) = ∫⁻ a, ρ {z | a * z ≤ x} ∂κ := by
              unfold productLaw
              rw [Measure.map_apply hmeas measurableSet_Iic, Measure.prod_apply (hmeas measurableSet_Iic)]
              rfl
            rw [h1, ← integral_toReal]
            · unfold mixtureCdf
              apply integral_congr_ae
              have : ∀ᵐ a ∂κ, 0 ≤ a := by
                rw [ae_iff]; simpa [not_le, Set.Iio] using hκ0
              filter_upwards [this] with a ha
              by_cases h0 : a = 0
              · subst h0; by_cases hx : 0 ≤ x <;> simp [hx]
              · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
                simp only [h0, if_false]
                rw [cdf_eq_real, measureReal_def]
                congr 2
                ext z; simp [le_div_iff₀ hpos, mul_comm]
            · exact (measurable_measure_prodMk_left (hmeas measurableSet_Iic)).aemeasurable
            · exact Filter.Eventually.of_forall (fun a => measure_lt_top _ _)
          have hPLtop : IsProbabilityMeasure (productLaw κ ρ) :=
            Measure.isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
          have hVcont : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ContinuousOn (Vlim ν) (Set.Icc 0 1) := by
            intro ν _
            have hne : ∀ l : ℝ, l < 1 → ({y : ℝ | 0 ≤ y ∧ l ≤ cdf ν y}).Nonempty := by
              intro l hl
              have := (tendsto_cdf_atTop (μ := ν)).eventually (eventually_ge_nhds hl)
              obtain ⟨y, hy⟩ := (this.and (eventually_ge_atTop 0)).exists
              exact ⟨y, hy.2, hy.1⟩
            have hmono : ∀ l l' : ℝ, l ≤ l' → l' < 1 → quantile (cdf ν) l ≤ quantile (cdf ν) l' := by
              intro l l' hll' hl'
              apply csInf_le_csInf ⟨0, fun y hy => hy.1⟩ (hne l' hl')
              intro y hy; exact ⟨hy.1, le_trans hll' hy.2⟩
            have hanti : ∀ t : ℝ, 0 < t → AntitoneOn (fun s => quantile (cdf ν) (1 - s)) (Set.uIcc t 1) := by
              intro t ht s hs s' hs' hss'
              have h1 : 0 < s := by
                rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]
              have h2 : 0 < s' := by linarith
              exact hmono _ _ (by linarith) (by linarith)
            by_cases hI : IntervalIntegrable (fun s => quantile (cdf ν) (1 - s)) volume 0 1
            · have := intervalIntegral.continuousOn_primitive_interval' hI (a := 0) (by simp)
              rw [Set.uIcc_of_le zero_le_one] at this
              exact this
            · have hz : ∀ t ∈ Set.Icc (0:ℝ) 1, Vlim ν t = 0 := by
                intro t ht
                rcases eq_or_lt_of_le ht.1 with h | h
                · subst h; simp [Vlim]
                · unfold Vlim
                  apply intervalIntegral.integral_undef
                  intro h0
                  exact hI (h0.trans (hanti t h).intervalIntegrable)
              exact (continuousOn_const (c := (0:ℝ))).congr hz
          obtain ⟨M, hM0, hMa⟩ : ∃ M, 0 ≤ M ∧ ∀ᵐ a ∂κ, 0 ≤ a ∧ a ≤ M := by
            obtain ⟨⟨M, hM⟩, hconv⟩ := hc
            have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
            refine ⟨M, hM0, ?_⟩
            have h1 : cdf κ M = 1 := by
              have := hconv M hM0
              have heq : ∀ᶠ N in atTop, (1:ℝ) = empCdf c N M := by
                filter_upwards [eventually_ge_atTop 1] with N hN
                unfold empCdf
                rw [Finset.filter_true_of_mem (fun n _ => (hM n).2), Finset.card_range]
                have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
                field_simp
              exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq) this |>.symm
            have h2 : κ (Set.Iic M) = 1 := by
              rw [cdf_eq_real, measureReal_def] at h1
              exact (ENNReal.toReal_eq_one_iff _).1 h1
            have h3 : κ (Set.Ioi M) = 0 := by
              rw [← Set.compl_Iic]; exact (prob_compl_eq_zero_iff measurableSet_Iic).2 h2
            have hA : ∀ᵐ a ∂κ, 0 ≤ a := by rw [ae_iff]; simpa [not_le, Set.Iio] using hκ0
            have hB : ∀ᵐ a ∂κ, a ≤ M := by rw [ae_iff]; simpa [not_le, Set.Ioi] using h3
            filter_upwards [hA, hB] with a ha hb using ⟨ha, hb⟩
          have hcostdiff : ∀ q1 q2 : ℝ, 0 ≤ q1 → q1 ≤ q2 →
              0 ≤ (∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (q1 / a))) ∂κ) -
                ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (q2 / a))) ∂κ ∧
              (∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (q1 / a))) ∂κ) -
                ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (q2 / a))) ∂κ ≤
                M * (cdf (productLaw κ ρ) q2 - cdf (productLaw κ ρ) q1) := by
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hmeasI : ∀ q : ℝ, Measurable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) := by
              intro q
              exact Measurable.ite (measurableSet_singleton 0) measurable_const
                (measurable_id.mul (measurable_const.sub (hcm.comp (measurable_const.div measurable_id))))
            have hintI : ∀ q : ℝ, Integrable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) κ := by
              intro q
              refine Integrable.mono' hκ1.norm (hmeasI q).aestronglyMeasurable ?_
              filter_upwards [hMa] with a ha
              split_ifs
              · simp
              · simp only [Real.norm_eq_abs, id, abs_mul]
                have h1 := cdf_nonneg ρ (q / a); have h2 := cdf_le_one ρ (q / a)
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - cdf ρ (q / a))]
                nlinarith [abs_nonneg a]
            have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
              intro x
              exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
            have hintC : ∀ x : ℝ, Integrable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) κ := by
              intro x
              refine Integrable.mono' (integrable_const (1:ℝ)) (hmeasC x).aestronglyMeasurable ?_
              filter_upwards with a
              split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
            intro q1 q2 hq1 hq12
            rw [hclause1, hclause1]
            unfold mixtureCdf
            rw [← integral_sub (hintI q1) (hintI q2), ← integral_sub (hintC q2) (hintC q1), ← integral_const_mul]
            constructor
            · apply integral_nonneg_of_ae
              filter_upwards [hMa] with a ha
              split_ifs with h
              · simp
              · have hp : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h)
                have := (cdf ρ).mono (div_le_div_of_nonneg_right hq12 hp.le)
                simp only [Pi.zero_apply]; nlinarith
            · apply integral_mono_ae ((hintI q1).sub (hintI q2)) (((hintC q2).sub (hintC q1)).const_mul M)
              filter_upwards [hMa] with a ha
              have hq2 : 0 ≤ q2 := le_trans hq1 hq12
              by_cases h : a = 0
              · simp [h, hq1, hq2]
              · have hp : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h)
                have := (cdf ρ).mono (div_le_div_of_nonneg_right hq12 hp.le)
                simp only [h, if_false, Pi.sub_apply]; nlinarith
          have hqF : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ l : ℝ, l < 1 →
              0 ≤ quantile (cdf ν) l ∧ l ≤ cdf ν (quantile (cdf ν) l) ∧
              ∀ y, 0 ≤ y → y < quantile (cdf ν) l → cdf ν y < l := by
            intro ν _ l hl
            have hne : ({y : ℝ | 0 ≤ y ∧ l ≤ cdf ν y}).Nonempty := by
              have := (tendsto_cdf_atTop (μ := ν)).eventually (eventually_ge_nhds hl)
              obtain ⟨y, hy⟩ := (this.and (eventually_ge_atTop 0)).exists
              exact ⟨y, hy.2, hy.1⟩
            have hbdd : BddBelow {y : ℝ | 0 ≤ y ∧ l ≤ cdf ν y} := ⟨0, fun y hy => hy.1⟩
            refine ⟨le_csInf hne (fun y hy => hy.1), ?_, ?_⟩
            · by_contra hlt
              push_neg at hlt
              have hrc := (cdf ν).right_continuous' (quantile (cdf ν) l)
              have : ∀ᶠ y in 𝓝[≥] (quantile (cdf ν) l), cdf ν y < l := hrc.eventually (eventually_lt_nhds hlt)
              obtain ⟨δ, hδ, hδy⟩ := Metric.mem_nhdsWithin_iff.1 this
              obtain ⟨y, hyS, hyl⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (quantile (cdf ν) l) (half_pos hδ))
              have hqy : quantile (cdf ν) l ≤ y := csInf_le hbdd hyS
              have hmem : quantile (cdf ν) l + δ / 2 ∈ Metric.ball (quantile (cdf ν) l) δ ∩ Set.Ici (quantile (cdf ν) l) := by
                refine ⟨?_, ?_⟩
                · rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_nonneg (by linarith)]; linarith
                · simp only [Set.mem_Ici]; linarith
              have h1 : cdf ν (quantile (cdf ν) l + δ / 2) < l := hδy hmem
              have h2 : cdf ν y ≤ cdf ν (quantile (cdf ν) l + δ / 2) := (cdf ν).mono hyl.le
              have h3 : l ≤ cdf ν y := hyS.2
              linarith
            · intro y hy0 hyq
              by_contra hge; push_neg at hge
              exact absurd (csInf_le hbdd ⟨hy0, hge⟩) (not_le.2 hyq)
          have hclause3 : ∃ t : ℝ, MaxFraction (fun s => Vlim (productLaw κ ρ) s - mixtureCost κ ρ s) t := by
            have hPL : IsProbabilityMeasure (productLaw κ ρ) := by
              unfold productLaw
              exact Measure.isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hmeasI : ∀ q : ℝ, Measurable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) := by
              intro q
              exact Measurable.ite (measurableSet_singleton 0) measurable_const
                (measurable_id.mul (measurable_const.sub (hcm.comp (measurable_const.div measurable_id))))
            have hintI : ∀ q : ℝ, Integrable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) κ := by
              intro q
              refine Integrable.mono' hκ1.norm (hmeasI q).aestronglyMeasurable ?_
              filter_upwards [hMa] with a ha
              split_ifs
              · simp
              · simp only [Real.norm_eq_abs, id, abs_mul]
                have h1 := cdf_nonneg ρ (q / a); have h2 := cdf_le_one ρ (q / a)
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - cdf ρ (q / a))]
                nlinarith [abs_nonneg a]
            have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
              intro x
              exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
            have hintC : ∀ x : ℝ, Integrable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) κ := by
              intro x
              refine Integrable.mono' (integrable_const (1:ℝ)) (hmeasC x).aestronglyMeasurable ?_
              filter_upwards with a
              split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
            set F := cdf (productLaw κ ρ) with hFdef
            set C : ℝ → ℝ := fun q => ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (q / a))) ∂κ with hCdef
            have hC0 : ∀ q, 0 ≤ q → 0 ≤ C q := by
              intro q hq
              apply integral_nonneg_of_ae
              filter_upwards [hMa] with a ha
              split_ifs
              · exact le_refl _
              · exact mul_nonneg ha.1 (by linarith [cdf_le_one ρ (q / a)])
            have hCb : ∀ q, 0 ≤ q → C q ≤ M * (1 - F q) := by
              intro q hq
              have : M * (1 - F q) = ∫ a, M * (1 - (if a = 0 then (if 0 ≤ q then (1:ℝ) else 0) else cdf ρ (q / a))) ∂κ := by
                rw [hclause1 q, integral_const_mul, integral_sub (integrable_const 1) (hintC q)]
                simp only [mixtureCdf, integral_const, smul_eq_mul, probReal_univ, one_mul]
              rw [this]
              apply integral_mono_ae (hintI q) (((integrable_const 1).sub (hintC q)).const_mul M)
              filter_upwards [hMa] with a ha
              by_cases h : a = 0
              · simp [h, hq]
              · simp only [h, if_false, Pi.sub_apply]
                have := cdf_le_one ρ (q / a)
                nlinarith
            have hFc : ∀ x, 0 < x → ContinuousAt F x := by
              intro x hx
              have : F = mixtureCdf κ ρ := funext hclause1
              rw [this]
              unfold mixtureCdf
              apply continuousAt_of_dominated (bound := fun _ => 1)
              · exact Filter.Eventually.of_forall (fun y => (hmeasC y).aestronglyMeasurable)
              · refine Filter.Eventually.of_forall (fun y => Filter.Eventually.of_forall (fun a => ?_))
                split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
              · exact integrable_const 1
              · refine Filter.Eventually.of_forall (fun a => ?_)
                by_cases h : a = 0
                · simp only [h, if_true]
                  refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr ?_
                  filter_upwards [eventually_gt_nhds hx] with y hy
                  simp [hy.le]
                · simp only [h, if_false]
                  exact (hρcont.comp (continuous_id.div_const a)).continuousAt
            have hmonoq : ∀ l l' : ℝ, l ≤ l' → l' < 1 → quantile F l ≤ quantile F l' := by
              intro l l' hll' hl'
              have hne : ({y : ℝ | 0 ≤ y ∧ l' ≤ F y}).Nonempty := by
                have := (tendsto_cdf_atTop (μ := productLaw κ ρ)).eventually (eventually_ge_nhds hl')
                obtain ⟨y, hy⟩ := (this.and (eventually_ge_atTop 0)).exists
                exact ⟨y, hy.2, hy.1⟩
              apply csInf_le_csInf ⟨0, fun y hy => hy.1⟩ hne
              intro y hy; exact ⟨hy.1, le_trans hll' hy.2⟩
            have hFq : ∀ t : ℝ, 0 < t → 0 < quantile F (1 - t) → F (quantile F (1 - t)) ≤ 1 - t := by
              intro t ht hq
              obtain ⟨_, _, h3⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
              have hT : Tendsto F (𝓝[<] (quantile F (1 - t))) (𝓝 (F (quantile F (1 - t)))) :=
                (hFc _ hq).tendsto.mono_left nhdsWithin_le_nhds
              apply le_of_tendsto hT
              filter_upwards [Ioo_mem_nhdsLT hq] with y hy
              exact (h3 y hy.1.le hy.2).le
            have hg : ∀ t, mixtureCost κ ρ t = if t = 0 then 0 else C (quantile F (1 - t)) := by
              intro t; rfl
            have hlip : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ t' ∈ Set.Icc (0:ℝ) 1, t ≤ t' →
                |mixtureCost κ ρ t' - mixtureCost κ ρ t| ≤ M * (t' - t) := by
              intro t ht t' ht' htt'
              rw [hg, hg]
              by_cases h0 : t = 0
              · subst h0
                by_cases h0' : t' = 0
                · simp [h0']
                · have htp : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm h0')
                  obtain ⟨hq0, hq1, _⟩ := hqF (productLaw κ ρ) (1 - t') (by linarith)
                  have a1 := hC0 _ hq0
                  have a2 := hCb _ hq0
                  simp only [h0', if_true, if_false, sub_zero]
                  rw [abs_of_nonneg a1]
                  nlinarith
              · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
                have h0' : t' ≠ 0 := by intro h; linarith
                simp only [h0, h0', if_false]
                obtain ⟨hq0, hq1, _⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
                obtain ⟨hq0', hq1', _⟩ := hqF (productLaw κ ρ) (1 - t') (by linarith)
                have hle : quantile F (1 - t') ≤ quantile F (1 - t) := hmonoq _ _ (by linarith) (by linarith)
                obtain ⟨d1, d2⟩ := hcostdiff _ _ hq0' hle
                rw [abs_of_nonneg d1]
                rcases eq_or_lt_of_le hq0 with hz | hz
                · have : quantile F (1 - t') = quantile F (1 - t) := by linarith
                  rw [this]; simp only [sub_self]; nlinarith
                · have := hFq t htp hz
                  nlinarith
            have hgc : ContinuousOn (mixtureCost κ ρ) (Set.Icc 0 1) := by
              have : LipschitzOnWith M.toNNReal (mixtureCost κ ρ) (Set.Icc 0 1) := by
                apply LipschitzOnWith.of_dist_le_mul
                intro x hx y hy
                rw [Real.coe_toNNReal _ hM0, Real.dist_eq, Real.dist_eq]
                rcases le_total x y with h | h
                · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
                  exact hlip x hx y hy h
                · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
                  exact hlip y hy x hx h
              exact this.continuousOn
            obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
              ((hVcont (productLaw κ ρ)).sub hgc)
            exact ⟨t, ht, fun s hs => hmax hs⟩
          have hwlln : ∀ (g : ℕ → ℝ → ℝ) (B : ℝ), (∀ i, Measurable (g i)) → (∀ i z, |g i z| ≤ B) →
              ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => P {ω | ε ≤ |(∑ i ∈ Finset.range N, g i (Z i ω)) / N -
                (∑ i ∈ Finset.range N, ∫ ω', g i (Z i ω') ∂P) / N|}) atTop (𝓝 0) := by
            intro g B hg hB ε hε
            set Y : ℕ → Ω → ℝ := fun i ω => g i (Z i ω) with hYdef
            have hYm : ∀ i, Measurable (Y i) := fun i => (hg i).comp (hZm i)
            have hYL : ∀ i, MemLp (Y i) 2 P := fun i =>
              memLp_of_bounded (a := -B) (b := B) (Filter.Eventually.of_forall (fun ω => abs_le.1 (hB i (Z i ω))))
                (hYm i).aestronglyMeasurable 2
            have hYi : iIndepFun Y P := hZi.comp (fun i => g i) hg
            have hvar : ∀ i, variance (Y i) P ≤ B ^ 2 := by
              intro i
              have := variance_le_sq_of_bounded (μ := P) (a := -B) (b := B)
                (Filter.Eventually.of_forall (fun ω => abs_le.1 (hB i (Z i ω)))) (hYm i).aemeasurable
              calc variance (Y i) P ≤ ((B - -B) / 2) ^ 2 := this
                _ = B ^ 2 := by ring
            have key : ∀ N : ℕ, 1 ≤ N → P {ω | ε ≤ |(∑ i ∈ Finset.range N, g i (Z i ω)) / N -
                (∑ i ∈ Finset.range N, ∫ ω', g i (Z i ω') ∂P) / N|} ≤ ENNReal.ofReal (B ^ 2 / (N * ε ^ 2)) := by
              intro N hN
              have hNpos : (0:ℝ) < N := by exact_mod_cast hN
              set S : Ω → ℝ := ∑ i ∈ Finset.range N, Y i with hS
              have hSL : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => hYL i)
              have hES : P[S] = ∑ i ∈ Finset.range N, ∫ ω', g i (Z i ω') ∂P := by
                rw [hS]; simp only [Finset.sum_apply]
                rw [integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
              have hVS : variance S P ≤ N * B ^ 2 := by
                rw [hS, IndepFun.variance_sum (fun i _ => hYL i)
                  (fun i _ j _ hij => hYi.indepFun hij)]
                calc ∑ i ∈ Finset.range N, variance (Y i) P ≤ ∑ i ∈ Finset.range N, B ^ 2 :=
                      Finset.sum_le_sum (fun i _ => hvar i)
                  _ = N * B ^ 2 := by simp
              have hset : {ω | ε ≤ |(∑ i ∈ Finset.range N, g i (Z i ω)) / N -
                  (∑ i ∈ Finset.range N, ∫ ω', g i (Z i ω') ∂P) / N|} = {ω | N * ε ≤ |S ω - P[S]|} := by
                ext ω
                simp only [Set.mem_ofPred_eq, hES, hS, Finset.sum_apply, hYdef]
                rw [← sub_div, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos, mul_comm]
                rw [integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
              rw [hset]
              refine (meas_ge_le_variance_div_sq hSL (mul_pos hNpos hε)).trans ?_
              apply ENNReal.ofReal_le_ofReal
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := sq_nonneg B
              calc variance S P * (N * ε ^ 2) ≤ (N * B ^ 2) * (N * ε ^ 2) :=
                    mul_le_mul_of_nonneg_right hVS (by positivity)
                _ = B ^ 2 * (N * ε) ^ 2 := by ring
            have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (B ^ 2 / (N * ε ^ 2))) atTop (𝓝 0) := by
              rw [← ENNReal.ofReal_zero]
              apply ENNReal.tendsto_ofReal
              have : Tendsto (fun N : ℕ => (B ^ 2 / ε ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 ((B ^ 2 / ε ^ 2) * 0)) :=
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
              rw [mul_zero] at this
              refine this.congr (fun N => ?_)
              field_simp
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop 1] with N hN using key N hN
          obtain ⟨Mc, hcMc⟩ := hc.1
          have hcnn : ∀ n, 0 ≤ c n ∧ c n ≤ max M Mc := fun n =>
            ⟨(hcMc n).1, le_trans (hcMc n).2 (le_max_right _ _)⟩
          have hMa' : ∀ᵐ a ∂κ, 0 ≤ a ∧ a ≤ max M Mc := by
            filter_upwards [hMa] with a ha using ⟨ha.1, le_trans ha.2 (le_max_left _ _)⟩
          have hdet : ∀ G : ℝ → ℝ, Continuous G → Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, G (c i)) / N) atTop
              (𝓝 (∫ a, G a ∂κ)) := by
            intro G hG
            set L := max M Mc + 1 with hL
            have hLpos : 0 < L := by have := le_max_left M Mc; linarith
            obtain ⟨B, hB⟩ : ∃ B, ∀ a ∈ Set.Icc 0 L, ‖G a‖ ≤ B :=
              isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn
            have hGint : Integrable G κ := by
              refine Integrable.mono' (integrable_const B) hG.aestronglyMeasurable ?_
              filter_upwards [hMa'] with a ha using hB a ⟨ha.1, by linarith [ha.2]⟩
            have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hG.continuousOn (s := Set.Icc 0 L))
            rw [Metric.uniformContinuousOn_iff] at hUC
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨η, hη, hηG⟩ := hUC (ε / 4) (by linarith)
            obtain ⟨K, hK⟩ := exists_nat_gt (L / η)
            have hKpos : (0:ℝ) < K := lt_trans (div_pos hLpos hη) hK
            have hLK : L / K < η := by
              rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hη] at hK; linarith
            set y : ℕ → ℝ := fun k => k * L / K with hy
            have hy0 : ∀ k, 0 ≤ y k := fun k => by simp only [hy]; positivity
            have hyK : y K = L := by simp only [hy]; field_simp
            set s : ℝ → ℝ := fun a => G L - ∑ k ∈ Finset.range K,
              (G (y (k+1)) - G (y k)) * (if a ≤ y k then (1:ℝ) else 0) with hs
            have hs_close : ∀ a ∈ Set.Icc 0 L, |G a - s a| < ε / 4 := by
              intro a ha
              set j := ⌈a * K / L⌉₊ with hj
              have hjle : ∀ k : ℕ, (a ≤ y k ↔ j ≤ k) := by
                intro k
                rw [hj, Nat.ceil_le]
                simp only [hy]
                rw [div_le_iff₀ hLpos, le_div_iff₀ hKpos]
              have hjK : j ≤ K := (hjle K).1 (by rw [hyK]; exact ha.2)
              have hsum : ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * (if a ≤ y k then (1:ℝ) else 0)
                  = G (y K) - G (y j) := by
                have h1 : ∀ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * (if a ≤ y k then (1:ℝ) else 0)
                    = if j ≤ k then G (y (k+1)) - G (y k) else 0 := by
                  intro k _
                  by_cases h : j ≤ k
                  · rw [if_pos ((hjle k).2 h), if_pos h, mul_one]
                  · rw [if_neg (fun h' => h ((hjle k).1 h')), if_neg h, mul_zero]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
                have h2 : (Finset.range K).filter (fun k => j ≤ k) = Finset.Ico j K := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                rw [h2, Finset.sum_Ico_eq_sum_range]
                have h3 := Finset.sum_range_sub (fun k => G (y (j + k))) (K - j)
                simp only [Nat.add_sub_cancel' hjK, add_zero] at h3
                rw [← h3]
                apply Finset.sum_congr rfl
                intro k _
                rfl
              have hsa : s a = G (y j) := by
                simp only [hs]; rw [hsum, hyK]; ring
              rw [hsa]
              have hyj0 : 0 ≤ y j := hy0 j
              have hyjL : y j ≤ L := by
                rw [← hyK]; simp only [hy]
                apply div_le_div_of_nonneg_right _ hKpos.le
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjK) hLpos.le
              have hayj : a ≤ y j := (hjle j).2 le_rfl
              have hyja : y j < a + L / K := by
                have hlt : (j:ℝ) < a * K / L + 1 := Nat.ceil_lt_add_one (by have := ha.1; positivity)
                simp only [hy]
                rw [div_lt_iff₀ hKpos]
                have : (a * K / L + 1) * L = a * K + L := by field_simp
                calc (j:ℝ) * L < (a * K / L + 1) * L := mul_lt_mul_of_pos_right hlt hLpos
                  _ = (a + L / K) * K := by rw [this]; field_simp
              have hd : dist a (y j) < η := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
              have := hηG a ha (y j) ⟨hyj0, hyjL⟩ hd
              rwa [Real.dist_eq] at this
            have hind : ∀ z : ℝ, Integrable (fun a : ℝ => if a ≤ z then (1:ℝ) else 0) κ := by
              intro z
              refine (integrable_const (1:ℝ)).mono'
                (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
                (ae_of_all _ (fun a => ?_))
              split_ifs <;> simp
            have hindI : ∀ z : ℝ, ∫ a, (if a ≤ z then (1:ℝ) else 0) ∂κ = cdf κ z := by
              intro z
              have : (fun a : ℝ => if a ≤ z then (1:ℝ) else 0) = (Set.Iic z).indicator 1 := by
                funext a; simp [Set.indicator, Set.mem_Iic]
              rw [this, integral_indicator_one measurableSet_Iic, cdf_eq_real]
            have hsint : Integrable s κ :=
              (integrable_const _).sub (integrable_finset_sum _ (fun k _ => (hind (y k)).const_mul _))
            have hsI : ∫ a, s a ∂κ = G L - ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * cdf κ (y k) := by
              simp only [hs]
              rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun k _ => (hind (y k)).const_mul _)),
                integral_finset_sum _ (fun k _ => (hind (y k)).const_mul _)]
              simp only [integral_const_mul, hindI, integral_const, smul_eq_mul, probReal_univ, one_mul]
            have hemp : ∀ N : ℕ, 1 ≤ N → (∑ i ∈ Finset.range N, s (c i)) / N =
                G L - ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * empCdf c N (y k) := by
              intro N hN
              have hNpos : (0:ℝ) < N := by exact_mod_cast hN
              simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, Finset.sum_boole]
              unfold empCdf
              rw [sub_div, Finset.sum_div]
              congr 1
              · field_simp
              · apply Finset.sum_congr rfl; intro k _; ring
            have hlim : Tendsto (fun N : ℕ => G L - ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * empCdf c N (y k))
                atTop (𝓝 (∫ a, s a ∂κ)) := by
              rw [hsI]
              exact tendsto_const_nhds.sub (tendsto_finset_sum _ (fun k _ => (hc.2 _ (hy0 k)).const_mul _))
            obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hlim (ε / 4) (by linarith)
            refine ⟨max N0 1, fun N hN => ?_⟩
            have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            have e2 := hN0 N (le_trans (le_max_left _ _) hN)
            rw [← hemp N hN1] at e2
            have e1 : |(∑ i ∈ Finset.range N, G (c i)) / N - (∑ i ∈ Finset.range N, s (c i)) / N| ≤ ε / 4 := by
              rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ i ∈ Finset.range N, |G (c i) - s (c i)| ≤ ∑ i ∈ Finset.range N, ε / 4 :=
                    Finset.sum_le_sum (fun i _ => (hs_close (c i) ⟨(hcnn i).1, by linarith [(hcnn i).2]⟩).le)
                _ = ε / 4 * N := by simp [mul_comm]
            have e3 : |∫ a, s a ∂κ - ∫ a, G a ∂κ| ≤ ε / 4 := by
              rw [← integral_sub hsint hGint]
              have := norm_integral_le_of_norm_le_const (μ := κ) (C := ε / 4) (f := fun a => s a - G a) (by
                filter_upwards [hMa'] with a ha
                rw [Real.norm_eq_abs, abs_sub_comm]
                exact (hs_close a ⟨ha.1, by linarith [ha.2]⟩).le)
              simpa [probReal_univ] using this
            rw [Real.dist_eq] at e2 ⊢
            calc |(∑ i ∈ Finset.range N, G (c i)) / N - ∫ a, G a ∂κ|
                ≤ |(∑ i ∈ Finset.range N, G (c i)) / N - (∑ i ∈ Finset.range N, s (c i)) / N| +
                  |(∑ i ∈ Finset.range N, s (c i)) / N - ∫ a, s a ∂κ| + |∫ a, s a ∂κ - ∫ a, G a ∂κ| := by
                  have := abs_sub_le ((∑ i ∈ Finset.range N, G (c i)) / N) ((∑ i ∈ Finset.range N, s (c i)) / N) (∫ a, s a ∂κ)
                  have := abs_sub_le ((∑ i ∈ Finset.range N, G (c i)) / N) (∫ a, s a ∂κ) (∫ a, G a ∂κ)
                  linarith
              _ < ε := by linarith
          have hempX : ∀ y : ℝ, 0 < y → ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => P {ω | ε ≤
              |empCdf (fun i => c i * Z i ω) N y - cdf (productLaw κ ρ) y|}) atTop (𝓝 0) := by
            intro y hy ε hε
            set G : ℝ → ℝ := fun a => if a ≤ 0 then 1 else cdf ρ (y / a) with hG
            have hGc : Continuous G := by
              rw [continuous_iff_continuousAt]
              intro a
              rcases lt_trichotomy a 0 with ha | ha | ha
              · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) a).congr ?_
                filter_upwards [eventually_lt_nhds ha] with b hb
                simp [hG, hb.le]
              · subst ha
                rw [continuousAt_iff_continuous_left_right]
                constructor
                · refine (continuousWithinAt_const (b := (1:ℝ))).congr (fun b hb => ?_) ?_
                  · simp [hG, Set.mem_Iic.1 hb]
                  · simp [hG]
                · rw [← continuousWithinAt_Ioi_iff_Ici]
                  have hG0 : G 0 = 1 := by simp [hG]
                  rw [ContinuousWithinAt, hG0]
                  have h1 : Tendsto (fun a : ℝ => y / a) (𝓝[>] 0) atTop := by
                    simp only [div_eq_mul_inv]
                    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hy
                  have h2 := (tendsto_cdf_atTop (μ := ρ)).comp h1
                  refine h2.congr' ?_
                  filter_upwards [self_mem_nhdsWithin] with b hb
                  simp [hG, not_le.2 (Set.mem_Ioi.1 hb)]
              · have hc : ContinuousAt (fun a : ℝ => cdf ρ (y / a)) a :=
                  (hρcont.continuousAt).comp (continuousAt_const.div continuousAt_id ha.ne')
                refine hc.congr ?_
                filter_upwards [eventually_gt_nhds ha] with b hb
                simp [hG, not_le.2 hb]
            have hGint : ∫ a, G a ∂κ = cdf (productLaw κ ρ) y := by
              rw [hclause1]
              unfold mixtureCdf
              apply integral_congr_ae
              filter_upwards [hMa'] with a ha
              by_cases h0 : a = 0
              · simp [hG, h0, hy.le]
              · have hp : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
                simp [hG, h0, not_le.2 hp]
            set g : ℕ → ℝ → ℝ := fun i z => if c i * z ≤ y then 1 else 0 with hg
            have hgm : ∀ i, Measurable (g i) := fun i =>
              Measurable.ite (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
                measurable_const measurable_const
            have hgB : ∀ i z, |g i z| ≤ 1 := by
              intro i z; simp only [hg]; split_ifs <;> simp
            have hmean : ∀ i, ∫ ω, g i (Z i ω) ∂P = G (c i) := by
              intro i
              rw [← integral_map (hZm i).aemeasurable (hgm i).aestronglyMeasurable, hZlaw i]
              by_cases h0 : c i = 0
              · simp [hg, hG, h0, hy.le]
              · have hp : 0 < c i := lt_of_le_of_ne (hcnn i).1 (Ne.symm h0)
                have : g i = (Set.Iic (y / c i)).indicator 1 := by
                  funext z; simp [hg, Set.indicator, le_div_iff₀ hp, mul_comm]
                rw [this, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
                simp [hG, not_le.2 hp]
            have hemp : ∀ N ω, empCdf (fun i => c i * Z i ω) N y = (∑ i ∈ Finset.range N, g i (Z i ω)) / N := by
              intro N ω; simp [empCdf, hg, Finset.sum_boole]
            have hd := hdet G hGc
            rw [hGint] at hd
            have hw := hwlln g 1 hgm hgB (ε / 2) (by linarith)
            obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hd (ε / 2) (by linarith)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop N0] with N hN
            apply measure_mono
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            rw [hemp] at hω
            have h3 := hN0 N hN
            rw [Real.dist_eq] at h3
            simp only [hmean]
            have := abs_sub_le ((∑ i ∈ Finset.range N, g i (Z i ω)) / N)
              ((∑ i ∈ Finset.range N, G (c i)) / N) (cdf (productLaw κ ρ) y)
            linarith
          have htop : (∀ (x : ℕ → ℝ) (N n : ℕ) (y : ℝ), ((Finset.range N).filter (fun i => y < x i)).card ≤ n →
              (Finset.range N).filter (fun i => y < x i) ⊆ topSet x N n) ∧
            (∀ (x : ℕ → ℝ) (N n : ℕ) (y : ℝ), n ≤ ((Finset.range N).filter (fun i => y < x i)).card →
              topSet x N n ⊆ (Finset.range N).filter (fun i => y < x i)) := by
            constructor
            · intro x N n y hA i hi
              have hi' := Finset.mem_filter.1 hi
              unfold topSet
              refine Finset.mem_filter.2 ⟨hi'.1, ?_⟩
              unfold rank
              have hsub : (Finset.range N).filter (fun j => x i < x j ∨ (x j = x i ∧ j < i)) ⊆
                  ((Finset.range N).filter (fun i => y < x i)).erase i := by
                intro j hj
                have hj' := Finset.mem_filter.1 hj
                refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hj'.1, ?_⟩⟩
                · rintro rfl
                  rcases hj'.2 with h | h
                  · exact lt_irrefl _ h
                  · exact lt_irrefl _ h.2
                · rcases hj'.2 with h | h
                  · exact lt_trans hi'.2 h
                  · rw [h.1]; exact hi'.2
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hi] at h1
              have h2 : 0 < ((Finset.range N).filter (fun i => y < x i)).card := Finset.card_pos.2 ⟨i, hi⟩
              omega
            · intro x N n y hA i hi
              unfold topSet at hi
              have hi' := Finset.mem_filter.1 hi
              refine Finset.mem_filter.2 ⟨hi'.1, ?_⟩
              by_contra hle
              push Not at hle
              have hsub : (Finset.range N).filter (fun i => y < x i) ⊆
                  (Finset.range N).filter (fun j => x i < x j ∨ (x j = x i ∧ j < i)) := by
                intro j hj
                have hj' := Finset.mem_filter.1 hj
                exact Finset.mem_filter.2 ⟨hj'.1, Or.inl (lt_of_le_of_lt hle hj'.2)⟩
              have h1 := Finset.card_le_card hsub
              have h2 := hi'.2
              unfold rank at h2
              omega
          have hcostT : ∀ y : ℝ, 0 ≤ y → ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => P {ω | ε ≤
              |(∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i) / N -
                ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (y / a))) ∂κ|}) atTop (𝓝 0) := by
            intro y hy ε hε
            set G : ℝ → ℝ := fun a => if a ≤ 0 then 0 else a * (1 - cdf ρ (y / a)) with hG
            have hGb : ∀ a, |G a| ≤ |a| := by
              intro a
              simp only [hG]
              split_ifs with h
              · simp
              · rw [abs_mul]
                have h1 := cdf_nonneg ρ (y / a); have h2 := cdf_le_one ρ (y / a)
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - cdf ρ (y / a))]
                nlinarith [abs_nonneg a]
            have hGc : Continuous G := by
              rw [continuous_iff_continuousAt]
              intro a
              rcases lt_trichotomy a 0 with ha | ha | ha
              · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) a).congr ?_
                filter_upwards [eventually_lt_nhds ha] with b hb
                simp [hG, hb.le]
              · subst ha
                have hG0 : G 0 = 0 := by simp [hG]
                rw [ContinuousAt, hG0]
                have ht : Tendsto (fun a : ℝ => |a|) (𝓝 0) (𝓝 0) := by
                  simpa using (continuous_abs.tendsto (0:ℝ))
                exact squeeze_zero_norm (fun a => by rw [Real.norm_eq_abs]; exact hGb a) ht
              · have hc : ContinuousAt (fun a : ℝ => a * (1 - cdf ρ (y / a))) a :=
                  continuousAt_id.mul (continuousAt_const.sub
                    ((hρcont.continuousAt).comp (continuousAt_const.div continuousAt_id ha.ne')))
                refine hc.congr ?_
                filter_upwards [eventually_gt_nhds ha] with b hb
                simp [hG, not_le.2 hb]
            have hGint : ∫ a, G a ∂κ = ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (y / a))) ∂κ := by
              apply integral_congr_ae
              filter_upwards [hMa'] with a ha
              by_cases h0 : a = 0
              · simp [hG, h0]
              · have hp : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
                simp [hG, h0, not_le.2 hp]
            set g : ℕ → ℝ → ℝ := fun i z => if y < c i * z then c i else 0 with hg
            have hgm : ∀ i, Measurable (g i) := fun i =>
              Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
                measurable_const measurable_const
            have hgB : ∀ i z, |g i z| ≤ max M Mc := by
              intro i z; simp only [hg]; split_ifs
              · rw [abs_of_nonneg (hcnn i).1]; exact (hcnn i).2
              · simp only [abs_zero]; exact le_trans (hcnn 0).1 (hcnn 0).2
            have hmean : ∀ i, ∫ ω, g i (Z i ω) ∂P = G (c i) := by
              intro i
              rw [← integral_map (hZm i).aemeasurable (hgm i).aestronglyMeasurable, hZlaw i]
              by_cases h0 : c i = 0
              · have : g i = fun _ => 0 := by funext z; simp [hg, h0, not_lt.2 hy]
                rw [this]; simp [hG, h0]
              · have hp : 0 < c i := lt_of_le_of_ne (hcnn i).1 (Ne.symm h0)
                have : g i = fun z => c i * (Set.Ioi (y / c i)).indicator 1 z := by
                  funext z; simp [hg, Set.indicator, div_lt_iff₀ hp, mul_comm]
                rw [this, integral_const_mul, integral_indicator_one measurableSet_Ioi]
                rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
                simp [hG, not_le.2 hp]
            have hemp : ∀ N ω, (∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i) =
                ∑ i ∈ Finset.range N, g i (Z i ω) := by
              intro N ω; rw [Finset.sum_filter]
            have hd := hdet G hGc
            rw [hGint] at hd
            have hw := hwlln g (max M Mc) hgm hgB (ε / 2) (by linarith)
            obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hd (ε / 2) (by linarith)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop N0] with N hN
            apply measure_mono
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            rw [hemp] at hω
            have h3 := hN0 N hN
            rw [Real.dist_eq] at h3
            simp only [hmean]
            have := abs_sub_le ((∑ i ∈ Finset.range N, g i (Z i ω)) / N)
              ((∑ i ∈ Finset.range N, G (c i)) / N)
              (∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (y / a))) ∂κ)
            linarith
          have hcbarpos : ∀ t : ℝ, 0 < t → 0 < quantile (cdf (productLaw κ ρ)) (1 - t) →
              TendstoInMeasure P (fun N ω => cbar c (fun i => c i * Z i ω) N t) atTop
                (fun _ => mixtureCost κ ρ t) := by
            intro t ht0 hq
            have hPL : IsProbabilityMeasure (productLaw κ ρ) := by
              unfold productLaw
              exact Measure.isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
            set F := cdf (productLaw κ ρ) with hFdef
            set q := quantile F (1 - t) with hqdef
            set C : ℝ → ℝ := fun y => ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (y / a))) ∂κ with hCdef
            have hmc : mixtureCost κ ρ t = C q := by
              simp only [mixtureCost, ht0.ne', if_false]; rfl
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
              intro x
              exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
            have hFc : ∀ x, 0 < x → ContinuousAt F x := by
              intro x hx
              have : F = mixtureCdf κ ρ := funext hclause1
              rw [this]
              unfold mixtureCdf
              apply continuousAt_of_dominated (bound := fun _ => 1)
              · exact Filter.Eventually.of_forall (fun y => (hmeasC y).aestronglyMeasurable)
              · refine Filter.Eventually.of_forall (fun y => Filter.Eventually.of_forall (fun a => ?_))
                split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
              · exact integrable_const 1
              · refine Filter.Eventually.of_forall (fun a => ?_)
                by_cases h : a = 0
                · simp only [h, if_true]
                  refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr ?_
                  filter_upwards [eventually_gt_nhds hx] with y hy
                  simp [hy.le]
                · simp only [h, if_false]
                  exact (hρcont.comp (continuous_id.div_const a)).continuousAt
            obtain ⟨hq0, hq1, hbelow⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
            have hFq : F q = 1 - t := by
              apply le_antisymm _ hq1
              have hT : Tendsto F (𝓝[<] q) (𝓝 (F q)) := (hFc _ hq).tendsto.mono_left nhdsWithin_le_nhds
              apply le_of_tendsto hT
              filter_upwards [Ioo_mem_nhdsLT hq] with y hy
              exact (hbelow y hy.1.le hy.2).le
            have ht1 : t < 1 := by
              by_contra h; push Not at h
              have : q = 0 := by
                apply le_antisymm _ hq0
                exact csInf_le ⟨0, fun y hy => hy.1⟩ ⟨le_refl 0, by linarith [cdf_nonneg (productLaw κ ρ) 0]⟩
              linarith
            rw [tendstoInMeasure_iff_dist]
            intro ε hε
            set δ := ε / (3 * (M + 1)) with hδ
            have hδpos : 0 < δ := by positivity
            have hMδ : M * δ < ε / 3 := by
              rw [hδ, mul_div_assoc']
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
            -- y' below q
            obtain ⟨η, hη, hηF⟩ := Metric.continuousAt_iff.1 (hFc q hq) δ hδpos
            set y' := max (q / 2) (q - η / 2) with hy'
            have hy'0 : 0 < y' := lt_of_lt_of_le (half_pos hq) (le_max_left _ _)
            have hy'q : y' < q := max_lt (by linarith) (by linarith)
            have hFy' : F q - F y' < δ := by
              have := hηF (x := y') (by
                rw [Real.dist_eq, abs_of_neg (by linarith)]
                have : q - η / 2 ≤ y' := le_max_right _ _
                linarith)
              rw [Real.dist_eq] at this
              have := neg_abs_le (F y' - F q)
              linarith
            have hFy'lt : F y' < 1 - t := hbelow y' hy'0.le hy'q
            -- y above q
            set l := 1 - t + min (δ / 2) (t / 2) with hl
            have hl1 : 1 - t < l := by
              have : 0 < min (δ / 2) (t / 2) := lt_min (by linarith) (by linarith)
              linarith
            have hl2 : l < 1 := by
              have : min (δ / 2) (t / 2) ≤ t / 2 := min_le_right _ _
              linarith
            obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop (μ := productLaw κ ρ)).eventually (eventually_gt_nhds hl2)).and
              (eventually_ge_atTop q) |>.exists
            have hIVT := intermediate_value_Icc hR.2 (f := F)
              (fun z hz => (hFc z (lt_of_lt_of_le hq hz.1)).continuousWithinAt)
            obtain ⟨y, hyI, hFy⟩ := hIVT ⟨by rw [hFq]; exact hl1.le, hR.1.le⟩
            have hyq : q < y := by
              rcases eq_or_lt_of_le hyI.1 with h | h
              · rw [← h] at hFy; rw [hFy] at hFq; linarith
              · exact h
            have hy0 : 0 < y := lt_trans hq hyq
            have hFyq : F y - F q ≤ δ := by
              rw [hFy, hFq, hl]; have : min (δ / 2) (t / 2) ≤ δ / 2 := min_le_left _ _; linarith
            -- C bounds
            obtain ⟨hCa1, hCa2⟩ := hcostdiff y' q hy'0.le hy'q.le
            obtain ⟨hCb1, hCb2⟩ := hcostdiff q y hq0 hyq.le
            -- margins
            set γ1 := (t - (1 - F y)) / 2 with hγ1d
            set γ2 := ((1 - F y') - t) / 2 with hγ2d
            have hγ1 : 0 < γ1 := by rw [hγ1d]; linarith
            have hγ2 : 0 < γ2 := by rw [hγ2d]; linarith
            have hfl : Tendsto (fun N : ℕ => (⌊(N:ℝ) * t⌋₊ : ℝ) / N) atTop (𝓝 t) := by
              have := (tendsto_nat_floor_mul_div_atTop (a := t) ht0.le).comp tendsto_natCast_atTop_atTop
              refine this.congr (fun N => ?_)
              simp [mul_comm]
            obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfl (min γ1 γ2) (lt_min hγ1 hγ2)
            have hsum := (((hempX y hy0 γ1 hγ1).add (hempX y' hy'0 γ2 hγ2)).add
              (hcostT y hy0.le (ε / 3) (by linarith))).add (hcostT y' hy'0.le (ε / 3) (by linarith))
            simp only [add_zero] at hsum
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop (max N1 1)] with N hN
            have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
            have hfN := hN1 N (le_trans (le_max_left _ _) hN)
            rw [Real.dist_eq] at hfN
            refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _)
              (add_le_add (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
            intro ω hω
            simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
            by_contra hcon
            push Not at hcon
            obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hcon
            set x : ℕ → ℝ := fun i => c i * Z i ω with hx
            set n := ⌊(N:ℝ) * t⌋₊ with hn
            have hcard : ∀ z : ℝ, (((Finset.range N).filter (fun i => z < x i)).card : ℝ) / N =
                1 - empCdf x N z := by
              intro z
              unfold empCdf
              have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => x i ≤ z)
              simp only [not_le, Finset.card_range] at this
              have h' : (((Finset.range N).filter (fun i => z < x i)).card : ℝ) =
                  N - ((Finset.range N).filter (fun i => x i ≤ z)).card := by
                have hc : (((Finset.range N).filter (fun i => x i ≤ z)).card : ℝ) +
                    (((Finset.range N).filter (fun i => z < x i)).card : ℝ) = N := by exact_mod_cast this
                linarith
              rw [h']; field_simp
            have hA1 : ((Finset.range N).filter (fun i => y < x i)).card ≤ n := by
              have h1 := hcard y
              have h2 : (((Finset.range N).filter (fun i => y < x i)).card : ℝ) / N < (n : ℝ) / N := by
                rw [h1]
                have := abs_lt.1 e1
                have := abs_lt.1 hfN
                have : min γ1 γ2 ≤ γ1 := min_le_left _ _
                linarith
              have := (div_lt_div_iff_of_pos_right hNpos).1 h2
              exact_mod_cast this.le
            have hA2 : n ≤ ((Finset.range N).filter (fun i => y' < x i)).card := by
              have h1 := hcard y'
              have h2 : (n : ℝ) / N < (((Finset.range N).filter (fun i => y' < x i)).card : ℝ) / N := by
                rw [h1]
                have := abs_lt.1 e2
                have := abs_lt.1 hfN
                have : min γ1 γ2 ≤ γ2 := min_le_right _ _
                linarith
              have := (div_lt_div_iff_of_pos_right hNpos).1 h2
              exact_mod_cast this.le
            have hs1 := htop.1 x N n y hA1
            have hs2 := htop.2 x N n y' hA2
            have hc1 : (∑ i ∈ (Finset.range N).filter (fun i => y < x i), c i) ≤ cost c x N n :=
              Finset.sum_le_sum_of_subset_of_nonneg hs1 (fun i _ _ => (hcnn i).1)
            have hc2 : cost c x N n ≤ (∑ i ∈ (Finset.range N).filter (fun i => y' < x i), c i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hs2 (fun i _ _ => (hcnn i).1)
            have hcb : cbar c x N t = cost c x N n / N := rfl
            rw [Real.dist_eq, hcb, hmc] at hω
            have d1 := div_le_div_of_nonneg_right hc1 hNpos.le
            have d2 := div_le_div_of_nonneg_right hc2 hNpos.le
            have f1 := abs_lt.1 e3
            have f2 := abs_lt.1 e4
            have g1 : C y' - C q ≤ M * δ := le_trans hCa2 (mul_le_mul_of_nonneg_left hFy'.le hM0)
            have g2 : C q - C y ≤ M * δ := le_trans hCb2 (mul_le_mul_of_nonneg_left hFyq hM0)
            have := le_abs.1 hω
            simp only [hCdef] at g1 g2 hω
            rcases le_abs.1 hω with h | h <;> linarith
          have hcbar0 : ∀ t : ℝ, 0 < t → t ≤ 1 → quantile (cdf (productLaw κ ρ)) (1 - t) = 0 →
              TendstoInMeasure P (fun N ω => cbar c (fun i => c i * Z i ω) N t) atTop
                (fun _ => mixtureCost κ ρ t) := by
            intro t ht0 ht1 hq
            have hPL : IsProbabilityMeasure (productLaw κ ρ) := by
              unfold productLaw
              exact Measure.isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
            set F := cdf (productLaw κ ρ) with hFdef
            set C : ℝ → ℝ := fun y => ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (y / a))) ∂κ with hCdef
            have hmc : mixtureCost κ ρ t = C 0 := by
              have hq' : quantile (cdf (productLaw κ ρ)) (1 - t) = 0 := hq
              simp only [mixtureCost, ht0.ne', if_false, hq']; rfl
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
              intro x
              exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
            have hFc : ∀ x, 0 < x → ContinuousAt F x := by
              intro x hx
              have : F = mixtureCdf κ ρ := funext hclause1
              rw [this]
              unfold mixtureCdf
              apply continuousAt_of_dominated (bound := fun _ => 1)
              · exact Filter.Eventually.of_forall (fun y => (hmeasC y).aestronglyMeasurable)
              · refine Filter.Eventually.of_forall (fun y => Filter.Eventually.of_forall (fun a => ?_))
                split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
              · exact integrable_const 1
              · refine Filter.Eventually.of_forall (fun a => ?_)
                by_cases h : a = 0
                · simp only [h, if_true]
                  refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr ?_
                  filter_upwards [eventually_gt_nhds hx] with y hy
                  simp [hy.le]
                · simp only [h, if_false]
                  exact (hρcont.comp (continuous_id.div_const a)).continuousAt
            obtain ⟨hq0, hq1, hbelow⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
            rw [hq] at hq1
            -- cdf ρ 0 = 0
            have hFρ0 : cdf ρ 0 = 0 := by
              apply le_antisymm _ (cdf_nonneg ρ 0)
              have hT : Tendsto (cdf ρ) (𝓝[<] 0) (𝓝 (cdf ρ 0)) :=
                (hρcont.tendsto 0).mono_left nhdsWithin_le_nhds
              apply le_of_tendsto hT
              filter_upwards [self_mem_nhdsWithin] with x hx
              rw [cdf_eq_real]
              have : ρ.real (Set.Iic x) ≤ ρ.real (Set.Iio 0) :=
                measureReal_mono (Set.Iic_subset_Iio.2 hx) (measure_ne_top _ _)
              have h0 : ρ.real (Set.Iio 0) = 0 := by simp [measureReal_def, hρ0]
              linarith
            have hC0 : C 0 = ∫ a, a ∂κ := by
              simp only [hCdef, zero_div, hFρ0, sub_zero, mul_one]
              apply integral_congr_ae
              filter_upwards with a
              split_ifs with h <;> simp [h]
            rw [tendstoInMeasure_iff_dist]
            intro ε hε
            set δ := ε / (3 * (M + 1)) with hδ
            have hδpos : 0 < δ := by positivity
            have hMδ : M * δ < ε / 3 := by
              rw [hδ, mul_div_assoc']
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
            -- find y > 0 with 1 - t < F y and F y - F 0 ≤ δ
            obtain ⟨y, hy0, hFy1, hFy2⟩ : ∃ y, 0 < y ∧ 1 - t < F y ∧ F y - F 0 ≤ δ := by
              obtain ⟨η, hη, hηF⟩ := Metric.continuousWithinAt_iff.1 ((F).right_continuous' 0) (δ / 2) (by linarith)
              have hy0F : F (η / 2) - F 0 < δ / 2 := by
                have := hηF (x := η / 2) (Set.mem_Ici.2 (by linarith)) (by
                  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
                rw [Real.dist_eq] at this
                exact lt_of_le_of_lt (le_abs_self _) this
              by_cases hcase : 1 - t < F (η / 2)
              · exact ⟨η / 2, by linarith, hcase, by linarith⟩
              · push Not at hcase
                set l := 1 - t + min (δ / 2) (t / 2) with hl
                have hm : 0 < min (δ / 2) (t / 2) := lt_min (by linarith) (by linarith)
                have hl1 : 1 - t < l := by linarith
                have hl2 : l < 1 := by
                  have : min (δ / 2) (t / 2) ≤ t / 2 := min_le_right _ _
                  linarith
                obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop (μ := productLaw κ ρ)).eventually (eventually_gt_nhds hl2)).and
                  (eventually_ge_atTop (η / 2)) |>.exists
                have hIVT := intermediate_value_Icc hR.2 (f := F)
                  (fun z hz => (hFc z (lt_of_lt_of_le (by linarith) hz.1)).continuousWithinAt)
                obtain ⟨y, hyI, hFy⟩ := hIVT ⟨by linarith, hR.1.le⟩
                refine ⟨y, lt_of_lt_of_le (by linarith) hyI.1, by rw [hFy]; exact hl1, ?_⟩
                rw [hFy]
                have : min (δ / 2) (t / 2) ≤ δ / 2 := min_le_left _ _
                linarith
            obtain ⟨_, hCb2⟩ := hcostdiff 0 y le_rfl hy0.le
            set γ1 := (t - (1 - F y)) / 2 with hγ1d
            have hγ1 : 0 < γ1 := by rw [hγ1d]; linarith
            have hfl : Tendsto (fun N : ℕ => (⌊(N:ℝ) * t⌋₊ : ℝ) / N) atTop (𝓝 t) := by
              have := (tendsto_nat_floor_mul_div_atTop (a := t) ht0.le).comp tendsto_natCast_atTop_atTop
              refine this.congr (fun N => ?_)
              simp [mul_comm]
            obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfl γ1 hγ1
            have hdid := hdet id continuous_id
            obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hdid (ε / 3) (by linarith)
            have hsum := (hempX y hy0 γ1 hγ1).add (hcostT y hy0.le (ε / 3) (by linarith))
            simp only [add_zero] at hsum
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop (max (max N1 N2) 1)] with N hN
            have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
            have hfN := hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
            have hdN := hN2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
            rw [Real.dist_eq] at hfN hdN
            refine le_trans (measure_mono ?_) (measure_union_le _ _)
            intro ω hω
            simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
            by_contra hcon
            push Not at hcon
            obtain ⟨e1, e3⟩ := hcon
            set x : ℕ → ℝ := fun i => c i * Z i ω with hx
            set n := ⌊(N:ℝ) * t⌋₊ with hn
            have hcard : ∀ z : ℝ, (((Finset.range N).filter (fun i => z < x i)).card : ℝ) / N =
                1 - empCdf x N z := by
              intro z
              unfold empCdf
              have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => x i ≤ z)
              simp only [not_le, Finset.card_range] at this
              have h' : (((Finset.range N).filter (fun i => z < x i)).card : ℝ) =
                  N - ((Finset.range N).filter (fun i => x i ≤ z)).card := by
                have hc : (((Finset.range N).filter (fun i => x i ≤ z)).card : ℝ) +
                    (((Finset.range N).filter (fun i => z < x i)).card : ℝ) = N := by exact_mod_cast this
                linarith
              rw [h']; field_simp
            have hA1 : ((Finset.range N).filter (fun i => y < x i)).card ≤ n := by
              have h1 := hcard y
              have h2 : (((Finset.range N).filter (fun i => y < x i)).card : ℝ) / N < (n : ℝ) / N := by
                rw [h1]
                have := abs_lt.1 e1
                have := abs_lt.1 hfN
                linarith
              have := (div_lt_div_iff_of_pos_right hNpos).1 h2
              exact_mod_cast this.le
            have hs1 := htop.1 x N n y hA1
            have hc1 : (∑ i ∈ (Finset.range N).filter (fun i => y < x i), c i) ≤ cost c x N n :=
              Finset.sum_le_sum_of_subset_of_nonneg hs1 (fun i _ _ => (hcnn i).1)
            have hc2 : cost c x N n ≤ ∑ i ∈ Finset.range N, c i := by
              unfold cost
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => (hcnn i).1)
            have hcb : cbar c x N t = cost c x N n / N := rfl
            rw [Real.dist_eq, hcb, hmc] at hω
            have d1 := div_le_div_of_nonneg_right hc1 hNpos.le
            have d2 := div_le_div_of_nonneg_right hc2 hNpos.le
            have f1 := abs_lt.1 e3
            have f2 := abs_lt.1 hdN
            have g2 : C 0 - C y ≤ M * δ := le_trans hCb2 (mul_le_mul_of_nonneg_left hFy2 hM0)
            simp only [id] at f2
            rw [← hC0] at f2
            simp only [hCdef] at g2 hω f2
            rcases le_abs.1 hω with h | h <;> linarith
          obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, ∀ y, H y =
              ∫ a, (if a = 0 then 0 else ∫ z in Set.Ioi (y / a), a * z ∂ρ) ∂κ := ⟨_, fun _ => rfl⟩
          have hmeasV : ∀ (w : ℕ → Ω → ℝ), (∀ i, Measurable (w i)) → ∀ N n : ℕ,
              Measurable (fun ω => ∑ i ∈ topSet (fun i => c i * Z i ω) N n, w i ω) := by
            intro w hw N n
            have hrank : ∀ i, Measurable (fun ω => rank (fun i => c i * Z i ω) N i) := by
              intro i
              have : (fun ω => rank (fun i => c i * Z i ω) N i) = fun ω => ∑ j ∈ Finset.range N,
                  if (c i * Z i ω < c j * Z j ω ∨ (c j * Z j ω = c i * Z i ω ∧ j < i)) then 1 else 0 := by
                funext ω; simp only [rank, Finset.card_filter]
              rw [this]
              refine Finset.measurable_sum _ (fun j _ => ?_)
              refine Measurable.ite ?_ measurable_const measurable_const
              refine MeasurableSet.union (measurableSet_lt ((hZm i).const_mul _) ((hZm j).const_mul _)) ?_
              refine MeasurableSet.inter (measurableSet_eq_fun ((hZm j).const_mul _) ((hZm i).const_mul _)) ?_
              exact MeasurableSet.const _
            have : (fun ω => ∑ i ∈ topSet (fun i => c i * Z i ω) N n, w i ω) = fun ω => ∑ i ∈ Finset.range N,
                if rank (fun i => c i * Z i ω) N i < n then w i ω else 0 := by
              funext ω; simp only [topSet, Finset.sum_filter]
            rw [this]
            refine Finset.measurable_sum _ (fun i _ => ?_)
            exact Measurable.ite (hrank i (measurableSet_Iio)) (hw i) measurable_const
          have hgainF : ∀ t : ℝ, t ≠ 0 → mixtureGain κ ρ t =
              H (quantile (cdf (productLaw κ ρ)) (1 - t)) - mixtureCost κ ρ t := by
            intro t ht
            set q := quantile (cdf (productLaw κ ρ)) (1 - t) with hq
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hρi : Integrable (fun z : ℝ => z) ρ := hρ1
            have hpt : ∀ a : ℝ, (if a = 0 then (0:ℝ) else ∫ z in Set.Ioi (q / a), a * (z - 1) ∂ρ) =
                (if a = 0 then (0:ℝ) else ∫ z in Set.Ioi (q / a), a * z ∂ρ) -
                  (if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) := by
              intro a
              by_cases ha : a = 0
              · simp [ha]
              · simp only [ha, if_false]
                have h1 : ∫ z in Set.Ioi (q / a), a * (z - 1) ∂ρ =
                    ∫ z in Set.Ioi (q / a), a * z ∂ρ - ∫ z in Set.Ioi (q / a), a ∂ρ := by
                  rw [← integral_sub]
                  · congr 1; funext z; ring
                  · exact (hρi.const_mul a).integrableOn
                  · exact (integrable_const a).integrableOn
                rw [h1, setIntegral_const]
                have h2 : ρ.real (Set.Ioi (q / a)) = 1 - cdf ρ (q / a) := by
                  rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
                rw [h2, smul_eq_mul]; ring
            have hmeasH : Measurable (fun a : ℝ => if a = 0 then (0:ℝ) else ∫ z in Set.Ioi (q / a), a * z ∂ρ) := by
              have hf : StronglyMeasurable (Function.uncurry fun (a z : ℝ) =>
                  if q / a < z then a * z else (0:ℝ)) := by
                apply Measurable.stronglyMeasurable
                exact Measurable.ite (measurableSet_lt (measurable_const.div measurable_fst) measurable_snd)
                  (measurable_fst.mul measurable_snd) measurable_const
              have := hf.integral_prod_right' (ν := ρ)
              refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
              have heq : (fun x => ∫ (y : ℝ), Function.uncurry (fun (a z : ℝ) => if q / a < z then a * z else (0:ℝ)) (x, y) ∂ρ)
                  = fun a : ℝ => ∫ z in Set.Ioi (q / a), a * z ∂ρ := by
                funext a
                simp only [Function.uncurry_apply_pair]
                rw [← integral_indicator measurableSet_Ioi]
                rfl
              rw [← heq]; exact this.measurable
            have hintH : Integrable (fun a : ℝ => if a = 0 then (0:ℝ) else ∫ z in Set.Ioi (q / a), a * z ∂ρ) κ := by
              refine Integrable.of_bound (C := M * ∫ z, |z| ∂ρ) hmeasH.aestronglyMeasurable ?_
              filter_upwards [hMa] with a ha
              by_cases h0 : a = 0
              · simp only [h0, if_true, norm_zero]; positivity
              · simp only [h0, if_false]
                calc ‖∫ z in Set.Ioi (q / a), a * z ∂ρ‖ ≤ ∫ z in Set.Ioi (q / a), ‖a * z‖ ∂ρ := norm_integral_le_integral_norm _
                  _ ≤ ∫ z, ‖a * z‖ ∂ρ := setIntegral_le_integral (hρi.const_mul a).norm (Eventually.of_forall (fun _ => norm_nonneg _))
                  _ = a * ∫ z, |z| ∂ρ := by
                    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg ha.1]; rw [integral_const_mul]
                  _ ≤ M * ∫ z, |z| ∂ρ := mul_le_mul_of_nonneg_right ha.2 (integral_nonneg (fun _ => abs_nonneg _))
            have hintC : Integrable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) κ := by
              refine Integrable.of_bound (C := M) ?_ ?_
              · exact (Measurable.ite (measurableSet_singleton 0) measurable_const
                  (measurable_id.mul (measurable_const.sub (hcm.comp (measurable_const.div measurable_id))))).aestronglyMeasurable
              · filter_upwards [hMa] with a ha
                by_cases h0 : a = 0
                · simp [h0, hM0]
                · simp only [h0, if_false, norm_mul, Real.norm_eq_abs, abs_of_nonneg ha.1]
                  have h1 := cdf_nonneg ρ (q / a); have h2 := cdf_le_one ρ (q / a)
                  rw [abs_of_nonneg (by linarith)]
                  nlinarith
            rw [hHdef q]
            simp only [mixtureGain, mixtureCost, ht, if_false]
            rw [← integral_sub hintH hintC]
            exact integral_congr_ae (Eventually.of_forall (fun a => hpt a))
          have hLLN : ∀ y : ℝ, 0 ≤ y → ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => P {ω | ε ≤
              |(∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i * Z i ω) / N - H y|}) atTop (𝓝 0) := by
            intro y hy ε hε
            set L := max M Mc with hLdef
            have hL0 : 0 ≤ L := le_trans hM0 (le_max_left _ _)
            have hcL : ∀ i, 0 ≤ c i ∧ c i ≤ L := hcnn
            have hZint : ∀ i, Integrable (Z i) P := by
              intro i
              have h1 : Integrable id (Measure.map (Z i) P) := by rw [hZlaw i]; exact hρ1
              exact (integrable_map_measure h1.aestronglyMeasurable (hZm i).aemeasurable).1 h1
            have htr : ∀ i (f : ℝ → ℝ), Measurable f → ∫ ω, f (Z i ω) ∂P = ∫ z, f z ∂ρ := by
              intro i f hf
              rw [← hZlaw i, integral_map (hZm i).aemeasurable hf.aestronglyMeasurable]
            have hbI : ∀ a : ℝ, Integrable (fun z : ℝ => |a| * |z|) ρ := fun a => (hρ1.abs).const_mul |a|
            have hsing : ∀ x : ℝ, ρ {x} = 0 := by
              intro x
              rw [← measure_cdf (μ := ρ), StieltjesFunction.measure_singleton,
                (hρcont.continuousAt.continuousWithinAt).leftLim_eq]
              simp
            -- tail integral
            set τ : ℝ → ℝ := fun K => ∫ z, max (z - K) 0 ∂ρ with hτdef
            have hτ0 : ∀ K, 0 ≤ τ K := fun K => integral_nonneg (fun z => le_max_right _ _)
            have hτ : Tendsto τ atTop (𝓝 0) := by
              have h0 : (0:ℝ) = ∫ z, (0:ℝ) ∂ρ := by simp
              rw [h0]
              apply tendsto_integral_filter_of_dominated_convergence (bound := fun z => |z|)
              · exact Eventually.of_forall (fun K => (by fun_prop : Measurable fun z : ℝ => max (z - K) 0).aestronglyMeasurable)
              · filter_upwards [eventually_ge_atTop (0:ℝ)] with K hK
                refine Eventually.of_forall (fun z => ?_)
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                rcases le_total (z - K) 0 with h | h
                · rw [max_eq_right h]; exact abs_nonneg _
                · rw [max_eq_left h]; have := le_abs_self z; linarith
              · exact hρ1.abs
              · refine Eventually.of_forall (fun z => ?_)
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [eventually_ge_atTop z] with K hK
                rw [max_eq_right (by linarith)]
            -- Ginf
            set Ginf : ℝ → ℝ := fun a => ∫ z, (if y < a * z then a * z else 0) ∂ρ with hGinf
            have hmeasInf : ∀ a : ℝ, Measurable (fun z : ℝ => if y < a * z then a * z else 0) := fun a =>
              Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
                (measurable_const.mul measurable_id) measurable_const
            have hintInf : ∀ a : ℝ, Integrable (fun z : ℝ => if y < a * z then a * z else 0) ρ := by
              intro a
              refine (hbI a).mono' (hmeasInf a).aestronglyMeasurable (Eventually.of_forall (fun z => ?_))
              split_ifs
              · rw [Real.norm_eq_abs, abs_mul]
              · simp; positivity
            have hGc : Continuous Ginf := by
              rw [continuous_iff_continuousAt]; intro a0
              apply continuousAt_of_dominated (bound := fun z => (|a0| + 1) * |z|)
              · exact Eventually.of_forall (fun a => (hmeasInf a).aestronglyMeasurable)
              · filter_upwards [Metric.ball_mem_nhds a0 one_pos] with a ha
                refine Eventually.of_forall (fun z => ?_)
                have hab : |a| ≤ |a0| + 1 := by
                  rw [Metric.mem_ball, Real.dist_eq] at ha
                  have := abs_sub_abs_le_abs_sub a a0; linarith
                split_ifs
                · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
                · simp; positivity
              · exact (hρ1.abs).const_mul _
              · by_cases hy0 : y = 0
                · refine Eventually.of_forall (fun z => ?_)
                  have : (fun a : ℝ => if y < a * z then a * z else 0) = fun a => max (a * z) 0 := by
                    funext a; rw [hy0]; split_ifs with h
                    · rw [max_eq_left h.le]
                    · rw [max_eq_right (not_lt.1 h)]
                  rw [this]
                  exact ((continuous_id.mul continuous_const).max continuous_const).continuousAt
                · have hnull : ∀ᵐ z ∂ρ, a0 * z ≠ y := by
                    rw [ae_iff]
                    by_cases ha0 : a0 = 0
                    · simp [ha0, Ne.symm hy0]
                    · refine measure_mono_null (fun z hz => ?_) (hsing (y / a0))
                      simp only [ne_eq, Decidable.not_not, Set.mem_setOf_eq] at hz
                      simp only [Set.mem_singleton_iff]
                      field_simp; linarith
                  filter_upwards [hnull] with z hz
                  have hT : Tendsto (fun a : ℝ => a * z) (𝓝 a0) (𝓝 (a0 * z)) :=
                    (continuous_id.mul continuous_const).continuousAt
                  rcases lt_or_gt_of_ne hz with h | h
                  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
                    filter_upwards [hT.eventually (eventually_lt_nhds h)] with a ha
                    simp [not_lt.2 ha.le]
                  · refine (show ContinuousAt (fun a : ℝ => a * z) a0 from hT).congr ?_
                    filter_upwards [hT.eventually (eventually_gt_nhds h)] with a ha
                    simp [ha]
            have hHeq : ∫ a, Ginf a ∂κ = H y := by
              rw [hHdef]
              apply integral_congr_ae
              filter_upwards [hMa'] with a ha
              by_cases ha0 : a = 0
              · simp [hGinf, ha0]
              · have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
                simp only [hGinf, ha0, if_false]
                rw [← integral_indicator measurableSet_Ioi]
                congr 1; funext z
                simp only [Set.indicator, Set.mem_Ioi, div_lt_iff₀ hapos, mul_comm z a]
            rw [ENNReal.tendsto_nhds_zero]
            intro e he
            obtain ⟨η, -, hηpos, hηe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
            have hη : 0 < η := ENNReal.ofReal_pos.1 hηpos
            set δ := min (ε / 8) (η * ε / 8) with hδdef
            have hδ : 0 < δ := lt_min (by positivity) (by positivity)
            obtain ⟨K, hKτ, hK0⟩ := ((hτ.eventually (gt_mem_nhds (show (0:ℝ) < δ / (L + 1) by positivity))).and
              (eventually_gt_atTop (0:ℝ))).exists
            have hLτ : L * τ K ≤ δ := by
              have h1 : (L + 1) * τ K < δ := by
                rw [lt_div_iff₀ (by positivity)] at hKτ; linarith
              nlinarith [hτ0 K]
            have hLτ1 : L * τ K ≤ ε / 8 := le_trans hLτ (min_le_left _ _)
            have hLτ2 : L * τ K ≤ η * ε / 8 := le_trans hLτ (min_le_right _ _)
            set ψ : ℝ → ℝ := fun z => min (max z 0) K with hψ
            have hψm : Measurable ψ := (measurable_id.max measurable_const).min measurable_const
            set g : ℕ → ℝ → ℝ := fun i z => if y < c i * z then c i * ψ z else 0 with hgdef
            have hgm : ∀ i, Measurable (g i) := fun i =>
              Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
                (measurable_const.mul hψm) measurable_const
            have hgB : ∀ i z, |g i z| ≤ L * K := by
              intro i z
              have h1 : 0 ≤ ψ z := le_min (le_max_right _ _) hK0.le
              have h2 : ψ z ≤ K := min_le_right _ _
              simp only [hgdef]
              split_ifs
              · rw [abs_of_nonneg (mul_nonneg (hcL i).1 h1)]
                exact mul_le_mul (hcL i).2 h2 h1 hL0
              · simp; positivity
            -- pointwise difference lemma
            have hpt : ∀ a z : ℝ, 0 ≤ a → 0 ≤ (if y < a * z then a * z else 0) - (if y < a * z then a * ψ z else 0) ∧
                (if y < a * z then a * z else 0) - (if y < a * z then a * ψ z else 0) ≤ a * max (z - K) 0 := by
              intro a z ha
              split_ifs with h
              · have hz : 0 < z := by
                  by_contra hz; push Not at hz
                  have : a * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hz
                  linarith
                have hψz : ψ z = min z K := by simp only [hψ, max_eq_left hz.le]
                rw [hψz]
                rcases le_total z K with hzK | hzK
                · rw [min_eq_left hzK, max_eq_right (by linarith)]; simp
                · rw [min_eq_right hzK, max_eq_left (by linarith)]
                  constructor <;> nlinarith
              · simp; exact mul_nonneg ha (le_max_right _ _)
            set GK : ℝ → ℝ := fun a => ∫ z, (if y < a * z then a * ψ z else 0) ∂ρ with hGK
            have hmeanK : ∀ i, ∫ ω, g i (Z i ω) ∂P = GK (c i) := fun i => htr i (g i) (hgm i)
            have hintK : ∀ a : ℝ, Integrable (fun z : ℝ => if y < a * z then a * ψ z else 0) ρ := by
              intro a
              refine (hbI a).mono' (Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
                (measurable_const.mul hψm) measurable_const).aestronglyMeasurable (Eventually.of_forall (fun z => ?_))
              have h1 : 0 ≤ ψ z := le_min (le_max_right _ _) hK0.le
              have h2 : ψ z ≤ |z| := le_trans (min_le_left _ _) (max_le (le_abs_self z) (abs_nonneg z))
              split_ifs
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
                exact mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
              · simp; positivity
            have hGdiff : ∀ a, 0 ≤ a → a ≤ L → 0 ≤ Ginf a - GK a ∧ Ginf a - GK a ≤ L * τ K := by
              intro a ha0 haL
              have hsub : Ginf a - GK a = ∫ z, ((if y < a * z then a * z else 0) - (if y < a * z then a * ψ z else 0)) ∂ρ := by
                rw [integral_sub (hintInf a) (hintK a)]
              rw [hsub]
              constructor
              · exact integral_nonneg (fun z => (hpt a z ha0).1)
              · have hτi : Integrable (fun z : ℝ => max (z - K) 0) ρ := by
                  refine (hρ1.abs.add (integrable_const K)).mono' (by fun_prop : Measurable fun z : ℝ => max (z - K) 0).aestronglyMeasurable
                    (Eventually.of_forall (fun z => ?_))
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                  have := le_abs_self z
                  exact max_le (by simp; linarith [abs_nonneg K, le_abs_self K, neg_abs_le K]) (by simp; positivity)
                calc ∫ z, ((if y < a * z then a * z else 0) - (if y < a * z then a * ψ z else 0)) ∂ρ
                    ≤ ∫ z, a * max (z - K) 0 ∂ρ :=
                      integral_mono ((hintInf a).sub (hintK a)) (hτi.const_mul a) (fun z => (hpt a z ha0).2)
                  _ = a * τ K := by rw [integral_const_mul]
                  _ ≤ L * τ K := mul_le_mul_of_nonneg_right haL (hτ0 K)
            have hRint : ∀ i, Integrable (fun ω => max (Z i ω - K) 0) P := fun i =>
              ((hZint i).sub (integrable_const K)).pos_part
            have hRmean : ∀ i, ∫ ω, max (Z i ω - K) 0 ∂P = τ K := fun i =>
              htr i (fun z => max (z - K) 0) (by fun_prop)
            have hW := (ENNReal.tendsto_nhds_zero.1 (hwlln g (L * K) hgm hgB (ε / 4) (by positivity)))
              (ENNReal.ofReal (η / 2)) (by simp; positivity)
            have hD := Metric.tendsto_nhds.1 (hdet Ginf hGc) (ε / 8) (by positivity)
            rw [hHeq] at hD
            filter_upwards [hW, hD, eventually_ge_atTop 1] with N hWN hDN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            set f : Ω → ℝ := fun ω => L * ((∑ i ∈ Finset.range N, max (Z i ω - K) 0) / N) with hfdef
            have hfint : Integrable f P :=
              ((integrable_finset_sum _ (fun i _ => hRint i)).div_const _).const_mul L
            have hfI : ∫ ω, f ω ∂P = L * τ K := by
              simp only [hfdef]
              rw [integral_const_mul, integral_div, integral_finset_sum _ (fun i _ => hRint i)]
              simp only [hRmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
            have hfnn : 0 ≤ᵐ[P] f := Eventually.of_forall (fun ω => mul_nonneg hL0
              (div_nonneg (Finset.sum_nonneg (fun i _ => le_max_right _ _)) hNpos.le))
            have hMk : P {ω | ε / 4 ≤ f ω} ≤ ENNReal.ofReal (η / 2) := by
              have h1 := mul_meas_ge_le_integral_of_nonneg hfnn hfint (ε / 4)
              rw [hfI] at h1
              rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
              apply ENNReal.ofReal_le_ofReal
              have h1' : ε / 4 * (P {ω | ε / 4 ≤ f ω}).toReal ≤ L * τ K := h1
              have h2 : ε / 4 * (P {ω | ε / 4 ≤ f ω}).toReal ≤ ε / 4 * (η / 2) := by linarith
              exact le_of_mul_le_mul_left h2 (by positivity)
            calc P {ω | ε ≤ |(∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i * Z i ω) / N - H y|}
                ≤ P ({ω | ε / 4 ≤ f ω} ∪ {ω | ε / 4 ≤ |(∑ i ∈ Finset.range N, g i (Z i ω)) / N -
                  (∑ i ∈ Finset.range N, ∫ ω', g i (Z i ω') ∂P) / N|}) := by
                  apply measure_mono
                  intro ω hω
                  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
                  by_contra hc
                  push Not at hc
                  obtain ⟨h1, h2⟩ := hc
                  rw [Finset.sum_filter] at hω
                  simp only [hmeanK] at h2
                  have hST : 0 ≤ (∑ i ∈ Finset.range N, (if y < c i * Z i ω then c i * Z i ω else 0)) -
                      ∑ i ∈ Finset.range N, g i (Z i ω) ∧
                      (∑ i ∈ Finset.range N, (if y < c i * Z i ω then c i * Z i ω else 0)) -
                      ∑ i ∈ Finset.range N, g i (Z i ω) ≤ L * ∑ i ∈ Finset.range N, max (Z i ω - K) 0 := by
                    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                    constructor
                    · exact Finset.sum_nonneg (fun i _ => (hpt (c i) (Z i ω) (hcL i).1).1)
                    · exact Finset.sum_le_sum (fun i _ => le_trans (hpt (c i) (Z i ω) (hcL i).1).2
                        (mul_le_mul_of_nonneg_right (hcL i).2 (le_max_right _ _)))
                  have hAB : 0 ≤ (∑ i ∈ Finset.range N, Ginf (c i)) - ∑ i ∈ Finset.range N, GK (c i) ∧
                      (∑ i ∈ Finset.range N, Ginf (c i)) - ∑ i ∈ Finset.range N, GK (c i) ≤ N * (L * τ K) := by
                    rw [← Finset.sum_sub_distrib]
                    constructor
                    · exact Finset.sum_nonneg (fun i _ => (hGdiff (c i) (hcL i).1 (hcL i).2).1)
                    · calc _ ≤ ∑ i ∈ Finset.range N, L * τ K :=
                            Finset.sum_le_sum (fun i _ => (hGdiff (c i) (hcL i).1 (hcL i).2).2)
                        _ = N * (L * τ K) := by simp
                  set S := ∑ i ∈ Finset.range N, (if y < c i * Z i ω then c i * Z i ω else 0)
                  set T := ∑ i ∈ Finset.range N, g i (Z i ω)
                  set A := ∑ i ∈ Finset.range N, GK (c i)
                  set B := ∑ i ∈ Finset.range N, Ginf (c i)
                  set R := ∑ i ∈ Finset.range N, max (Z i ω - K) 0
                  have e1 : S / N - T / N ≤ L * (R / N) := by
                    rw [← sub_div, mul_div_assoc']; exact div_le_div_of_nonneg_right hST.2 hNpos.le
                  have e1' : 0 ≤ S / N - T / N := by rw [← sub_div]; exact div_nonneg hST.1 hNpos.le
                  have e3 : B / N - A / N ≤ L * τ K := by
                    rw [← sub_div, div_le_iff₀ hNpos]; linarith [hAB.2]
                  have e3' : 0 ≤ B / N - A / N := by rw [← sub_div]; exact div_nonneg hAB.1 hNpos.le
                  rw [Real.dist_eq] at hDN
                  have k1 := abs_lt.1 h2
                  have k2 := abs_lt.1 hDN
                  have h1' : L * (R / N) < ε / 4 := h1
                  have k3 : |S / N - H y| < ε := by
                    rw [abs_lt]; constructor <;> linarith
                  linarith
              _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
                  le_trans (measure_union_le _ _) (add_le_add hMk hWN)
              _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
              _ ≤ e := hηe.le
          obtain ⟨hVH, hHlip⟩ : (∀ t : ℝ, 0 < t → t ≤ 1 → Vlim (productLaw κ ρ) t = H (quantile (cdf (productLaw κ ρ)) (1 - t))) ∧
            (∀ y1 y2 : ℝ, 0 ≤ y1 → y1 ≤ y2 → 0 ≤ H y1 - H y2 ∧
              H y1 - H y2 ≤ y2 * (cdf (productLaw κ ρ) y2 - cdf (productLaw κ ρ) y1)) := by
            set ν := productLaw κ ρ with hνdef
            set F := cdf ν with hFdef
            have hFm : Measurable F := (cdf ν).mono.measurable
            have hm : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_fst.mul measurable_snd
            have hνint : Integrable (fun x : ℝ => x) ν := by
              rw [hνdef, productLaw]
              refine (integrable_map_measure (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable hm.aemeasurable).2 ?_
              exact hκ1.mul_prod hρ1
            have hIoc : ∀ y1 y2, ν (Set.Ioc y1 y2) = ENNReal.ofReal (F y2 - F y1) := by
              intro y1 y2
              have := StieltjesFunction.measure_Ioc (cdf ν) y1 y2
              rwa [measure_cdf] at this
            have hIoi : ∀ y, ν (Set.Ioi y) = ENNReal.ofReal (1 - F y) := by
              intro y
              have := StieltjesFunction.measure_Ioi (cdf ν) (tendsto_cdf_atTop (μ := ν)) y
              rwa [measure_cdf] at this
            have hHx : ∀ y, 0 ≤ y → H y = ∫ x in Set.Ioi y, x ∂ν := by
              intro y hy
              rw [hHdef, ← integral_indicator measurableSet_Ioi, hνdef, productLaw,
                integral_map (f := (Set.Ioi y).indicator (fun x : ℝ => x)) hm.aemeasurable
                  ((stronglyMeasurable_id.indicator measurableSet_Ioi).aestronglyMeasurable)]
              have hint : Integrable (fun p : ℝ × ℝ => (Set.Ioi y).indicator (fun x : ℝ => x) (p.1 * p.2))
                  (κ.prod ρ) := by
                refine Integrable.mono' (hκ1.mul_prod hρ1).norm
                  ((stronglyMeasurable_id.indicator measurableSet_Ioi).measurable.comp hm).aestronglyMeasurable
                  (Filter.Eventually.of_forall (fun p => ?_))
                simp only [Set.indicator, Real.norm_eq_abs, id]
                split_ifs <;> simp [abs_mul] <;> positivity
              rw [integral_prod _ hint]
              refine integral_congr_ae ?_
              filter_upwards [hMa] with a ha
              by_cases h0 : a = 0
              · simp [h0, Set.indicator, not_lt.2 hy]
              · have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
                simp only [h0, if_false]
                rw [← integral_indicator measurableSet_Ioi]
                congr 1; funext z
                simp only [Set.indicator, Set.mem_Ioi]
                have : y / a < z ↔ y < a * z := by rw [div_lt_iff₀ hapos, mul_comm]
                by_cases hz : y < a * z
                · rw [if_pos hz, if_pos (this.2 hz)]
                · rw [if_neg hz, if_neg (fun h => hz (this.1 h))]
            refine ⟨?_, ?_⟩
            swap
            · intro y1 y2 h1 h12
              rw [hHx y1 h1, hHx y2 (h1.trans h12), ← Set.Ioc_union_Ioi_eq_Ioi h12,
                setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hνint.integrableOn
                  hνint.integrableOn]
              simp only [add_sub_cancel_right]
              constructor
              · exact setIntegral_nonneg measurableSet_Ioc (fun x hx => h1.trans hx.1.le)
              · calc ∫ x in Set.Ioc y1 y2, x ∂ν ≤ ∫ x in Set.Ioc y1 y2, y2 ∂ν :=
                      setIntegral_mono_on hνint.integrableOn (integrableOn_const (by simp)) measurableSet_Ioc
                        (fun x hx => hx.2)
                  _ = y2 * (F y2 - F y1) := by
                    rw [setIntegral_const, smul_eq_mul, measureReal_def, hIoc,
                      ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono h12))]
                    ring
            · intro t ht0 ht1
              have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
              have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
                intro x
                exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
              have hFc : ∀ x, 0 < x → ContinuousAt F x := by
                intro x hx
                have : F = mixtureCdf κ ρ := funext hclause1
                rw [this]
                unfold mixtureCdf
                apply continuousAt_of_dominated (bound := fun _ => 1)
                · exact Filter.Eventually.of_forall (fun y => (hmeasC y).aestronglyMeasurable)
                · refine Filter.Eventually.of_forall (fun y => Filter.Eventually.of_forall (fun a => ?_))
                  split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
                · exact integrable_const 1
                · refine Filter.Eventually.of_forall (fun a => ?_)
                  by_cases h : a = 0
                  · simp only [h, if_true]
                    refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr ?_
                    filter_upwards [eventually_gt_nhds hx] with y hy
                    simp [hy.le]
                  · simp only [h, if_false]
                    exact (hρcont.comp (continuous_id.div_const a)).continuousAt
              have hqF' : ∀ l : ℝ, l < 1 → 0 ≤ quantile F l ∧ l ≤ F (quantile F l) ∧
                  ∀ y, 0 ≤ y → y < quantile F l → F y < l := fun l hl => hqF ν l hl
              set q := quantile F (1 - t) with hqdef
              obtain ⟨hq0, hq1, hbelow⟩ := hqF' (1 - t) (by linarith)
              rw [← hqdef] at hq0 hq1 hbelow
              have hFq : 0 < q → F q = 1 - t := by
                intro hq
                apply le_antisymm _ hq1
                have hT : Tendsto F (𝓝[<] q) (𝓝 (F q)) := (hFc _ hq).tendsto.mono_left nhdsWithin_le_nhds
                apply le_of_tendsto hT
                filter_upwards [Ioo_mem_nhdsLT hq] with y hy
                exact (hbelow y hy.1.le hy.2).le
              have key : ∀ u, 0 ≤ u → min t (1 - F u) = 1 - F (max q u) := by
                intro u hu
                rcases lt_or_ge u q with h | h
                · rw [max_eq_left h.le, hFq (lt_of_le_of_lt hu h)]
                  have := hbelow u hu h
                  rw [min_eq_left (by linarith)]; ring
                · rw [max_eq_right h]
                  have := F.mono h
                  exact min_eq_right (by linarith)
              have hslice : ∀ s, 0 < s → {u : ℝ | 0 ≤ u ∧ F u < 1 - s} = Set.Ico 0 (quantile F (1 - s)) := by
                intro s hs
                obtain ⟨_, h2, h3⟩ := hqF' (1 - s) (by linarith)
                ext u
                simp only [Set.mem_ofPred_eq, Set.mem_Ico]
                constructor
                · rintro ⟨hu, hFu⟩
                  refine ⟨hu, ?_⟩
                  by_contra hc
                  push Not at hc
                  have := F.mono hc
                  linarith
                · rintro ⟨hu, huq⟩
                  exact ⟨hu, h3 u hu huq⟩
              have hanti : AntitoneOn (fun s => quantile F (1 - s)) (Set.Ioc 0 t) := by
                intro s hs s' hs' hss'
                obtain ⟨_, h2, _⟩ := hqF' (1 - s) (by linarith [hs.1])
                obtain ⟨h0', _, h3'⟩ := hqF' (1 - s') (by linarith [hs'.1])
                by_contra hc
                push Not at hc
                have := h3' _ (hqF' (1 - s) (by linarith [hs.1])).1 hc
                linarith
              set T : Set (ℝ × ℝ) := {p | (0 < p.1 ∧ p.1 ≤ t) ∧ 0 ≤ p.2 ∧ F p.2 < 1 - p.1} with hTdef
              set S : Set (ℝ × ℝ) := {p | q < p.1 ∧ 0 ≤ p.2 ∧ p.2 < p.1} with hSdef
              have hT : MeasurableSet T :=
                ((measurableSet_lt measurable_const measurable_fst).inter
                  (measurableSet_le measurable_fst measurable_const)).inter
                  ((measurableSet_le measurable_const measurable_snd).inter
                    (measurableSet_lt (hFm.comp measurable_snd) (measurable_const.sub measurable_fst)))
              have hS : MeasurableSet S :=
                (measurableSet_lt measurable_const measurable_fst).inter
                  ((measurableSet_le measurable_const measurable_snd).inter
                    (measurableSet_lt measurable_snd measurable_fst))
              have hV1 : Vlim ν t = ((volume.prod volume) T).toReal := by
                rw [Vlim, intervalIntegral.integral_of_le ht0.le,
                  integral_eq_lintegral_of_nonneg_ae
                    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
                      (fun s hs => (hqF' (1 - s) (by linarith [hs.1])).1)))
                    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable,
                  Measure.prod_apply hT, ← lintegral_indicator measurableSet_Ioc]
                congr 1
                refine lintegral_congr (fun s => ?_)
                by_cases hs : s ∈ Set.Ioc 0 t
                · rw [Set.indicator_of_mem hs]
                  have : Prod.mk s ⁻¹' T = Set.Ico 0 (quantile F (1 - s)) := by
                    rw [← hslice s hs.1]
                    ext u
                    simp [hTdef, hs.1, hs.2]
                  rw [this, Real.volume_Ico, sub_zero]
                · rw [Set.indicator_of_notMem hs]
                  have : Prod.mk s ⁻¹' T = ∅ := by
                    ext u
                    simp only [hTdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                    rintro ⟨h1, _⟩
                    exact hs h1
                  rw [this, measure_empty]
              have hH1 : H q = ((ν.prod volume) S).toReal := by
                rw [hHx q hq0, integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ => x)
                    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
                      (fun x hx => hq0.trans (le_of_lt hx))))
                    measurable_id.aestronglyMeasurable,
                  Measure.prod_apply hS, ← lintegral_indicator measurableSet_Ioi]
                congr 1
                refine lintegral_congr (fun x => ?_)
                by_cases hx : x ∈ Set.Ioi q
                · rw [Set.indicator_of_mem hx]
                  have : Prod.mk x ⁻¹' S = Set.Ico 0 x := by
                    ext u
                    simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico]
                    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
                  rw [this, Real.volume_Ico, sub_zero]
                · rw [Set.indicator_of_notMem hx]
                  have : Prod.mk x ⁻¹' S = ∅ := by
                    ext u
                    simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                    rintro ⟨h1, _⟩
                    exact hx h1
                  rw [this, measure_empty]
              rw [hV1, hH1, Measure.prod_apply_symm hT, Measure.prod_apply_symm hS]
              congr 1
              refine lintegral_congr (fun u => ?_)
              by_cases hu : 0 ≤ u
              · have e1 : (fun s => (s, u)) ⁻¹' T = Set.Ioc 0 t ∩ Set.Iio (1 - F u) := by
                  ext s
                  simp only [hTdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioc,
                    Set.mem_Iio, hu, true_and]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
                have e2 : (fun x => (x, u)) ⁻¹' S = Set.Ioi (max q u) := by
                  ext x
                  simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, max_lt_iff, hu, true_and]
                rw [e1, e2, hIoi, ← key u hu]
                have hw : 0 ≤ 1 - F u := by linarith [cdf_le_one ν u]
                apply le_antisymm
                · calc volume (Set.Ioc 0 t ∩ Set.Iio (1 - F u)) ≤ volume (Set.Ioc 0 (min t (1 - F u))) := by
                        apply measure_mono
                        rintro s ⟨⟨h1, h2⟩, h3⟩
                        exact ⟨h1, le_min h2 (le_of_lt h3)⟩
                    _ = ENNReal.ofReal (min t (1 - F u)) := by rw [Real.volume_Ioc, sub_zero]
                · calc ENNReal.ofReal (min t (1 - F u)) = volume (Set.Ioo 0 (min t (1 - F u))) := by
                        rw [Real.volume_Ioo, sub_zero]
                    _ ≤ volume (Set.Ioc 0 t ∩ Set.Iio (1 - F u)) := by
                        apply measure_mono
                        rintro s ⟨h1, h2⟩
                        rw [lt_min_iff] at h2
                        exact ⟨⟨h1, h2.1.le⟩, h2.2⟩
              · have e1 : (fun s => (s, u)) ⁻¹' T = ∅ := by
                  ext s
                  simp only [hTdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  rintro ⟨_, h, _⟩
                  exact hu h
                have e2 : (fun x => (x, u)) ⁻¹' S = ∅ := by
                  ext x
                  simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  rintro ⟨_, h, _⟩
                  exact hu h
                rw [e1, e2, measure_empty, measure_empty]
          have hVbarpos : ∀ t : ℝ, 0 < t → t ≤ 1 →
              TendstoInMeasure P (fun N ω => Vbar (fun i => c i * Z i ω) N t) atTop
                (fun _ => Vlim (productLaw κ ρ) t) := by
            intro t ht0 ht1
            obtain ⟨hq0, hq1, hbelow⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
            set F := cdf (productLaw κ ρ) with hFdef
            set q := quantile F (1 - t) with hqdef
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
              intro x
              exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
            have hFc : ∀ x, 0 < x → ContinuousAt F x := by
              intro x hx
              have : F = mixtureCdf κ ρ := funext hclause1
              rw [this]
              unfold mixtureCdf
              apply continuousAt_of_dominated (bound := fun _ => 1)
              · exact Filter.Eventually.of_forall (fun y => (hmeasC y).aestronglyMeasurable)
              · refine Filter.Eventually.of_forall (fun y => Filter.Eventually.of_forall (fun a => ?_))
                split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
              · exact integrable_const 1
              · refine Filter.Eventually.of_forall (fun a => ?_)
                by_cases h : a = 0
                · simp only [h, if_true]
                  refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr ?_
                  filter_upwards [eventually_gt_nhds hx] with y hy
                  simp [hy.le]
                · simp only [h, if_false]
                  exact (hρcont.comp (continuous_id.div_const a)).continuousAt
            have hfl : Tendsto (fun N : ℕ => (⌊(N:ℝ) * t⌋₊ : ℝ) / N) atTop (𝓝 t) := by
              have := (tendsto_nat_floor_mul_div_atTop (a := t) ht0.le).comp tendsto_natCast_atTop_atTop
              refine this.congr (fun N => ?_)
              simp [mul_comm]
            have hcard : ∀ (x : ℕ → ℝ) (N : ℕ), (0:ℝ) < N → ∀ z : ℝ,
                (((Finset.range N).filter (fun i => z < x i)).card : ℝ) / N = 1 - empCdf x N z := by
              intro x N hNpos z
              unfold empCdf
              have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => x i ≤ z)
              simp only [not_le, Finset.card_range] at this
              have h' : (((Finset.range N).filter (fun i => z < x i)).card : ℝ) =
                  N - ((Finset.range N).filter (fun i => x i ≤ z)).card := by
                have hc : (((Finset.range N).filter (fun i => x i ≤ z)).card : ℝ) +
                    (((Finset.range N).filter (fun i => z < x i)).card : ℝ) = N := by exact_mod_cast this
                linarith
              rw [h']; field_simp
            have hNull : P {ω | ∃ i, Z i ω < 0} = 0 := by
              have : {ω | ∃ i, Z i ω < 0} = ⋃ i, Z i ⁻¹' Set.Iio 0 := by ext ω; simp
              rw [this, measure_iUnion_null_iff]; intro i
              rw [← Measure.map_apply (hZm i) measurableSet_Iio, hZlaw i, hρ0]
            have hLow : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 ≤ y ∧ H q - ε / 4 ≤ H y ∧
                Tendsto (fun N : ℕ => P {ω | V (fun i => c i * Z i ω) N ⌊(N:ℝ) * t⌋₊ <
                  ∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i * Z i ω}) atTop (𝓝 0) := by
              intro ε hε
              obtain ⟨R0, hR0⟩ : ∃ R0, 1 - t / 2 < F R0 :=
                ((tendsto_cdf_atTop (μ := productLaw κ ρ)).eventually (eventually_gt_nhds (by linarith : 1 - t / 2 < 1))).exists
              set R := max R0 (q + 1) with hRdef
              have hR1 : q + 1 ≤ R := le_max_right _ _
              have hFR : 1 - t / 2 < F R := lt_of_lt_of_le hR0 (F.mono (le_max_left _ _))
              set η := min (ε / (4 * (R + 1))) (t / 2) with hηdef
              have hη : 0 < η := lt_min (by positivity) (by linarith)
              have hηt : η ≤ t / 2 := min_le_right _ _
              have hηε : η ≤ ε / (4 * (R + 1)) := min_le_left _ _
              have hrc := F.right_continuous' q
              have hev : ∀ᶠ y in 𝓝[≥] q, F y < F q + η := hrc.eventually (eventually_lt_nhds (by linarith))
              obtain ⟨δ, hδ, hδy⟩ := Metric.mem_nhdsWithin_iff.1 hev
              set y1 := q + min (δ / 2) (1 / 2) with hy1def
              have hm0 : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
              have hm1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
              have hm2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
              have hy1q : q < y1 := by linarith
              have hFy1 : F y1 < F q + η := by
                apply hδy
                refine ⟨?_, ?_⟩
                · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
                · simp only [Set.mem_Ici]; linarith
              obtain ⟨y, hyq, hyR, hFy1t, hFyq⟩ : ∃ y, q < y ∧ y ≤ R ∧ 1 - t < F y ∧ F y - F q ≤ η := by
                by_cases hc : 1 - t < F y1
                · exact ⟨y1, hy1q, by linarith, hc, by linarith⟩
                · push Not at hc
                  have hIVT := intermediate_value_Icc (show y1 ≤ R by linarith) (f := F)
                    (fun z hz => (hFc z (by linarith [hz.1])).continuousWithinAt)
                  obtain ⟨y, hyI, hFy⟩ := hIVT ⟨(by linarith : F y1 ≤ 1 - t + η), (by linarith : 1 - t + η ≤ F R)⟩
                  exact ⟨y, by linarith [hyI.1], hyI.2, by linarith, by linarith⟩
              have hy0 : 0 < y := by linarith
              refine ⟨y, hy0.le, ?_, ?_⟩
              · have h1 := (hHlip q y hq0 hyq.le).2
                have h2 : y * (F y - F q) ≤ R * η :=
                  mul_le_mul hyR hFyq (by linarith [F.mono hyq.le]) (by linarith)
                have h3 : R * η ≤ R * (ε / (4 * (R + 1))) := mul_le_mul_of_nonneg_left hηε (by linarith)
                have h4 : R * (ε / (4 * (R + 1))) ≤ ε / 4 := by
                  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith
                linarith
              · set γ1 := (F y - (1 - t)) / 2 with hγ1d
                have hγ1 : 0 < γ1 := by rw [hγ1d]; linarith
                obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfl γ1 hγ1
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hempX y hy0 γ1 hγ1)
                  (Filter.Eventually.of_forall (fun N => zero_le)) ?_
                filter_upwards [eventually_ge_atTop (max N1 1)] with N hN
                have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
                have hfN := hN1 N (le_trans (le_max_left _ _) hN)
                rw [Real.dist_eq] at hfN
                calc P {ω | V (fun i => c i * Z i ω) N ⌊(N:ℝ) * t⌋₊ <
                      ∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i * Z i ω}
                    ≤ P ({ω | γ1 ≤ |empCdf (fun i => c i * Z i ω) N y - F y|} ∪ {ω | ∃ i, Z i ω < 0}) := by
                      apply measure_mono
                      intro ω hω
                      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
                      by_contra hcon
                      push Not at hcon
                      obtain ⟨e1, e2⟩ := hcon
                      set x : ℕ → ℝ := fun i => c i * Z i ω with hx
                      set n := ⌊(N:ℝ) * t⌋₊ with hn
                      have hA1 : ((Finset.range N).filter (fun i => y < x i)).card ≤ n := by
                        have h1 := hcard x N hNpos y
                        have h2 : (((Finset.range N).filter (fun i => y < x i)).card : ℝ) / N < (n : ℝ) / N := by
                          rw [h1]
                          have := abs_lt.1 e1
                          have := abs_lt.1 hfN
                          linarith
                        have := (div_lt_div_iff_of_pos_right hNpos).1 h2
                        exact_mod_cast this.le
                      have hs1 := htop.1 x N n y hA1
                      have hsum : (∑ i ∈ (Finset.range N).filter (fun i => y < x i), x i) ≤
                          ∑ i ∈ topSet x N n, x i :=
                        Finset.sum_le_sum_of_subset_of_nonneg hs1 (fun i _ _ => mul_nonneg (hcnn i).1 (e2 i))
                      have hV : V x N n = ∑ i ∈ topSet x N n, x i := rfl
                      rw [hV] at hω
                      linarith
                  _ ≤ P {ω | γ1 ≤ |empCdf (fun i => c i * Z i ω) N y - F y|} + P {ω | ∃ i, Z i ω < 0} :=
                      measure_union_le _ _
                  _ = P {ω | γ1 ≤ |empCdf (fun i => c i * Z i ω) N y - F y|} := by rw [hNull, add_zero]
            have hUp : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 ≤ y ∧ H y ≤ H q + ε / 4 ∧
                Tendsto (fun N : ℕ => P {ω | ∑ i ∈ (Finset.range N).filter (fun i => y < c i * Z i ω), c i * Z i ω
                  < V (fun i => c i * Z i ω) N ⌊(N:ℝ) * t⌋₊}) atTop (𝓝 0) := by
              intro ε hε
              by_cases hqpos : 0 < q
              · set η' := ε / (4 * (q + 1)) with hη'def
                have hη' : 0 < η' := by positivity
                obtain ⟨d, hd, hdF⟩ := Metric.continuousAt_iff.1 (hFc q hqpos) η' hη'
                set y' := max (q / 2) (q - d / 2) with hy'
                have hy'0 : 0 < y' := lt_of_lt_of_le (half_pos hqpos) (le_max_left _ _)
                have hy'q : y' < q := max_lt (by linarith) (by linarith)
                have hFy' : F q - F y' < η' := by
                  have := hdF (x := y') (by
                    rw [Real.dist_eq, abs_of_neg (by linarith)]
                    have : q - d / 2 ≤ y' := le_max_right _ _
                    linarith)
                  rw [Real.dist_eq] at this
                  have := neg_abs_le (F y' - F q)
                  linarith
                have hFy'lt : F y' < 1 - t := hbelow y' hy'0.le hy'q
                refine ⟨y', hy'0.le, ?_, ?_⟩
                · have h1 := (hHlip y' q hy'0.le hy'q.le).2
                  have h2 : q * (F q - F y') ≤ q * η' := mul_le_mul_of_nonneg_left hFy'.le hq0
                  have h4 : q * η' ≤ ε / 4 := by
                    rw [hη'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
                    nlinarith
                  linarith
                · set γ2 := ((1 - F y') - t) / 2 with hγ2d
                  have hγ2 : 0 < γ2 := by rw [hγ2d]; linarith
                  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfl γ2 hγ2
                  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hempX y' hy'0 γ2 hγ2)
                    (Filter.Eventually.of_forall (fun N => zero_le)) ?_
                  filter_upwards [eventually_ge_atTop (max N1 1)] with N hN
                  have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
                  have hfN := hN1 N (le_trans (le_max_left _ _) hN)
                  rw [Real.dist_eq] at hfN
                  apply measure_mono
                  intro ω hω
                  simp only [Set.mem_ofPred_eq] at hω ⊢
                  by_contra e1
                  push Not at e1
                  set x : ℕ → ℝ := fun i => c i * Z i ω with hx
                  set n := ⌊(N:ℝ) * t⌋₊ with hn
                  have hA2 : n ≤ ((Finset.range N).filter (fun i => y' < x i)).card := by
                    have h1 := hcard x N hNpos y'
                    have h2 : (n : ℝ) / N < (((Finset.range N).filter (fun i => y' < x i)).card : ℝ) / N := by
                      rw [h1]
                      have := abs_lt.1 e1
                      have := abs_lt.1 hfN
                      linarith
                    have := (div_lt_div_iff_of_pos_right hNpos).1 h2
                    exact_mod_cast this.le
                  have hs2 := htop.2 x N n y' hA2
                  have hsum : ∑ i ∈ topSet x N n, x i ≤ (∑ i ∈ (Finset.range N).filter (fun i => y' < x i), x i) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hs2
                      (fun i hi _ => le_of_lt (lt_trans hy'0 (Finset.mem_filter.1 hi).2))
                  have hV : V x N n = ∑ i ∈ topSet x N n, x i := rfl
                  rw [hV] at hω
                  linarith
              · have hq : q = 0 := le_antisymm (not_lt.1 hqpos) hq0
                refine ⟨0, le_rfl, by rw [hq]; linarith, ?_⟩
                have hempty : ∀ N : ℕ, {ω | ∑ i ∈ (Finset.range N).filter (fun i => (0:ℝ) < c i * Z i ω), c i * Z i ω
                    < V (fun i => c i * Z i ω) N ⌊(N:ℝ) * t⌋₊} = ∅ := by
                  intro N
                  ext ω
                  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
                  set x : ℕ → ℝ := fun i => c i * Z i ω with hx
                  set n := ⌊(N:ℝ) * t⌋₊ with hn
                  have hV : V x N n = ∑ i ∈ topSet x N n, x i := rfl
                  rw [hV]
                  calc ∑ i ∈ topSet x N n, x i
                      = ∑ i ∈ (topSet x N n).filter (fun i => 0 < x i), x i +
                        ∑ i ∈ (topSet x N n).filter (fun i => ¬ 0 < x i), x i :=
                        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                    _ ≤ ∑ i ∈ (topSet x N n).filter (fun i => 0 < x i), x i + 0 :=
                        add_le_add_right (Finset.sum_nonpos (fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2)) _
                    _ ≤ ∑ i ∈ (Finset.range N).filter (fun i => 0 < x i), x i := by
                        rw [add_zero]
                        exact Finset.sum_le_sum_of_subset_of_nonneg
                          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
                          (fun i hi _ => le_of_lt (Finset.mem_filter.1 hi).2)
                simp only [hempty, measure_empty]
                exact tendsto_const_nhds
            rw [hVH t ht0 ht1, tendstoInMeasure_iff_dist]
            intro ε hε
            obtain ⟨y, hy0, hHy, hTy⟩ := hLow ε hε
            obtain ⟨y', hy'0, hHy', hTy'⟩ := hUp ε hε
            have hsum := ((hTy.add hTy').add (hLLN y hy0 (ε / 4) (by linarith))).add (hLLN y' hy'0 (ε / 4) (by linarith))
            simp only [add_zero] at hsum
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop 1] with N hN
            have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
            refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _)
              (add_le_add (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
            intro ω hω
            simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
            by_contra hcon
            push Not at hcon
            obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hcon
            have hvb : Vbar (fun i => c i * Z i ω) N t = V (fun i => c i * Z i ω) N ⌊(N:ℝ) * t⌋₊ / N := rfl
            rw [Real.dist_eq, hvb] at hω
            have d1 := div_le_div_of_nonneg_right e1 hNpos.le
            have d2 := div_le_div_of_nonneg_right e2 hNpos.le
            have f1 := abs_lt.1 e3
            have f2 := abs_lt.1 e4
            rcases le_abs.1 hω with h | h <;> linarith
          have hVbar : ∀ t ∈ Set.Icc (0:ℝ) 1,
              TendstoInMeasure P (fun N ω => Vbar (fun i => c i * Z i ω) N t) atTop
                (fun _ => Vlim (productLaw κ ρ) t) := by
            intro t ht
            by_cases h0 : t = 0
            · subst h0
              have hV : ∀ N ω, Vbar (fun i => c i * Z i ω) N 0 = 0 := by
                intro N ω; simp [Vbar, V, topSet]
              have h1 : Vlim (productLaw κ ρ) 0 = 0 := by simp [Vlim]
              intro ε hε; simp [hV, h1, not_le.2 hε]
            · exact hVbarpos t (lt_of_le_of_ne ht.1 (Ne.symm h0)) ht.2
          have hcbar : ∀ t ∈ Set.Icc (0:ℝ) 1,
              TendstoInMeasure P (fun N ω => cbar c (fun i => c i * Z i ω) N t) atTop
                (fun _ => mixtureCost κ ρ t) := by
            intro t ht
            by_cases h0 : t = 0
            · subst h0
              have hC : ∀ N ω, cbar c (fun i => c i * Z i ω) N 0 = 0 := by
                intro N ω; simp [cbar, cost, topSet]
              have h2 : mixtureCost κ ρ 0 = 0 := by simp [mixtureCost]
              intro ε hε; simp [hC, h2, not_le.2 hε]
            · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
              haveI : IsProbabilityMeasure (productLaw κ ρ) := hPLtop
              rcases eq_or_lt_of_le (hqF (productLaw κ ρ) (1 - t) (sub_lt_self 1 htp)).1 with hq | hq
              · exact hcbar0 t htp ht.2 hq.symm
              · exact hcbarpos t htp hq
          have hgc : ContinuousOn (mixtureCost κ ρ) (Set.Icc 0 1) := by
            have hPL : IsProbabilityMeasure (productLaw κ ρ) := by
              unfold productLaw
              exact Measure.isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
            have hcm : Measurable (cdf ρ) := (cdf ρ).mono.measurable
            have hmeasI : ∀ q : ℝ, Measurable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) := by
              intro q
              exact Measurable.ite (measurableSet_singleton 0) measurable_const
                (measurable_id.mul (measurable_const.sub (hcm.comp (measurable_const.div measurable_id))))
            have hintI : ∀ q : ℝ, Integrable (fun a : ℝ => if a = 0 then (0:ℝ) else a * (1 - cdf ρ (q / a))) κ := by
              intro q
              refine Integrable.mono' hκ1.norm (hmeasI q).aestronglyMeasurable ?_
              filter_upwards [hMa] with a ha
              split_ifs
              · simp
              · simp only [Real.norm_eq_abs, id, abs_mul]
                have h1 := cdf_nonneg ρ (q / a); have h2 := cdf_le_one ρ (q / a)
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - cdf ρ (q / a))]
                nlinarith [abs_nonneg a]
            have hmeasC : ∀ x : ℝ, Measurable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) := by
              intro x
              exact Measurable.ite (measurableSet_singleton 0) measurable_const (hcm.comp (measurable_const.div measurable_id))
            have hintC : ∀ x : ℝ, Integrable (fun a : ℝ => if a = 0 then (if 0 ≤ x then (1:ℝ) else 0) else cdf ρ (x / a)) κ := by
              intro x
              refine Integrable.mono' (integrable_const (1:ℝ)) (hmeasC x).aestronglyMeasurable ?_
              filter_upwards with a
              split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
            set F := cdf (productLaw κ ρ) with hFdef
            set C : ℝ → ℝ := fun q => ∫ a, (if a = 0 then 0 else a * (1 - cdf ρ (q / a))) ∂κ with hCdef
            have hC0 : ∀ q, 0 ≤ q → 0 ≤ C q := by
              intro q hq
              apply integral_nonneg_of_ae
              filter_upwards [hMa] with a ha
              split_ifs
              · exact le_refl _
              · exact mul_nonneg ha.1 (by linarith [cdf_le_one ρ (q / a)])
            have hCb : ∀ q, 0 ≤ q → C q ≤ M * (1 - F q) := by
              intro q hq
              have : M * (1 - F q) = ∫ a, M * (1 - (if a = 0 then (if 0 ≤ q then (1:ℝ) else 0) else cdf ρ (q / a))) ∂κ := by
                rw [hclause1 q, integral_const_mul, integral_sub (integrable_const 1) (hintC q)]
                simp only [mixtureCdf, integral_const, smul_eq_mul, probReal_univ, one_mul]
              rw [this]
              apply integral_mono_ae (hintI q) (((integrable_const 1).sub (hintC q)).const_mul M)
              filter_upwards [hMa] with a ha
              by_cases h : a = 0
              · simp [h, hq]
              · simp only [h, if_false, Pi.sub_apply]
                have := cdf_le_one ρ (q / a)
                nlinarith
            have hFc : ∀ x, 0 < x → ContinuousAt F x := by
              intro x hx
              have : F = mixtureCdf κ ρ := funext hclause1
              rw [this]
              unfold mixtureCdf
              apply continuousAt_of_dominated (bound := fun _ => 1)
              · exact Filter.Eventually.of_forall (fun y => (hmeasC y).aestronglyMeasurable)
              · refine Filter.Eventually.of_forall (fun y => Filter.Eventually.of_forall (fun a => ?_))
                split_ifs <;> simp [abs_of_nonneg (cdf_nonneg ρ _), cdf_le_one]
              · exact integrable_const 1
              · refine Filter.Eventually.of_forall (fun a => ?_)
                by_cases h : a = 0
                · simp only [h, if_true]
                  refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr ?_
                  filter_upwards [eventually_gt_nhds hx] with y hy
                  simp [hy.le]
                · simp only [h, if_false]
                  exact (hρcont.comp (continuous_id.div_const a)).continuousAt
            have hmonoq : ∀ l l' : ℝ, l ≤ l' → l' < 1 → quantile F l ≤ quantile F l' := by
              intro l l' hll' hl'
              have hne : ({y : ℝ | 0 ≤ y ∧ l' ≤ F y}).Nonempty := by
                have := (tendsto_cdf_atTop (μ := productLaw κ ρ)).eventually (eventually_ge_nhds hl')
                obtain ⟨y, hy⟩ := (this.and (eventually_ge_atTop 0)).exists
                exact ⟨y, hy.2, hy.1⟩
              apply csInf_le_csInf ⟨0, fun y hy => hy.1⟩ hne
              intro y hy; exact ⟨hy.1, le_trans hll' hy.2⟩
            have hFq : ∀ t : ℝ, 0 < t → 0 < quantile F (1 - t) → F (quantile F (1 - t)) ≤ 1 - t := by
              intro t ht hq
              obtain ⟨_, _, h3⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
              have hT : Tendsto F (𝓝[<] (quantile F (1 - t))) (𝓝 (F (quantile F (1 - t)))) :=
                (hFc _ hq).tendsto.mono_left nhdsWithin_le_nhds
              apply le_of_tendsto hT
              filter_upwards [Ioo_mem_nhdsLT hq] with y hy
              exact (h3 y hy.1.le hy.2).le
            have hg : ∀ t, mixtureCost κ ρ t = if t = 0 then 0 else C (quantile F (1 - t)) := by
              intro t; rfl
            have hlip : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ t' ∈ Set.Icc (0:ℝ) 1, t ≤ t' →
                |mixtureCost κ ρ t' - mixtureCost κ ρ t| ≤ M * (t' - t) := by
              intro t ht t' ht' htt'
              rw [hg, hg]
              by_cases h0 : t = 0
              · subst h0
                by_cases h0' : t' = 0
                · simp [h0']
                · have htp : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm h0')
                  obtain ⟨hq0, hq1, _⟩ := hqF (productLaw κ ρ) (1 - t') (by linarith)
                  have a1 := hC0 _ hq0
                  have a2 := hCb _ hq0
                  simp only [h0', if_true, if_false, sub_zero]
                  rw [abs_of_nonneg a1]
                  nlinarith
              · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
                have h0' : t' ≠ 0 := by intro h; linarith
                simp only [h0, h0', if_false]
                obtain ⟨hq0, hq1, _⟩ := hqF (productLaw κ ρ) (1 - t) (by linarith)
                obtain ⟨hq0', hq1', _⟩ := hqF (productLaw κ ρ) (1 - t') (by linarith)
                have hle : quantile F (1 - t') ≤ quantile F (1 - t) := hmonoq _ _ (by linarith) (by linarith)
                obtain ⟨d1, d2⟩ := hcostdiff _ _ hq0' hle
                rw [abs_of_nonneg d1]
                rcases eq_or_lt_of_le hq0 with hz | hz
                · have : quantile F (1 - t') = quantile F (1 - t) := by linarith
                  rw [this]; simp only [sub_self]; nlinarith
                · have := hFq t htp hz
                  nlinarith
            have hgc : ContinuousOn (mixtureCost κ ρ) (Set.Icc 0 1) := by
              have : LipschitzOnWith M.toNNReal (mixtureCost κ ρ) (Set.Icc 0 1) := by
                apply LipschitzOnWith.of_dist_le_mul
                intro x hx y hy
                rw [Real.coe_toNNReal _ hM0, Real.dist_eq, Real.dist_eq]
                rcases le_total x y with h | h
                · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
                  exact hlip x hx y hy h
                · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
                  exact hlip y hy x hx h
              exact this.continuousOn
            exact hgc
          have hVcont' : ContinuousOn (Vlim (productLaw κ ρ)) (Set.Icc 0 1) := hVcont (productLaw κ ρ)
          have hE1 : ∀ t : ℝ, MaxFraction (fun s => Vlim (productLaw κ ρ) s - mixtureCost κ ρ s) t →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, optProfit P (fun i ω => c i * Z i ω) c N ≤
              N * (Vlim (productLaw κ ρ) t - mixtureCost κ ρ t + ε) := by
            intro t ht
            intro ε hε
            set B := max M Mc with hBdef
            have hB0 : 0 ≤ B := le_trans hM0 (le_max_left _ _)
            have htopmono : ∀ (x : ℕ → ℝ) (N n n' : ℕ), n ≤ n' → topSet x N n ⊆ topSet x N n' := by
              intro x N n n' h i hi
              simp only [topSet, Finset.mem_filter] at hi ⊢
              exact ⟨hi.1, lt_of_lt_of_le hi.2 h⟩
            have hVmono : ∀ (x : ℕ → ℝ) (N n n' : ℕ), (∀ i, 0 ≤ x i) → n ≤ n' → V x N n ≤ V x N n' := by
              intro x N n n' hx h
              exact Finset.sum_le_sum_of_subset_of_nonneg (htopmono x N n n' h) (fun i _ _ => hx i)
            have hcmono : ∀ (x : ℕ → ℝ) (N n n' : ℕ), n ≤ n' → cost c x N n ≤ cost c x N n' := by
              intro x N n n' h
              exact Finset.sum_le_sum_of_subset_of_nonneg (htopmono x N n n' h) (fun i _ _ => (hcnn i).1)
            have hcost0 : ∀ (x : ℕ → ℝ) (N n : ℕ), 0 ≤ cost c x N n := fun x N n =>
              Finset.sum_nonneg (fun i _ => (hcnn i).1)
            have hVle : ∀ (x : ℕ → ℝ) (N n : ℕ), V x N n ≤ ∑ i ∈ Finset.range N, |x i| := by
              intro x N n
              calc V x N n ≤ ∑ i ∈ topSet x N n, |x i| := Finset.sum_le_sum (fun i _ => le_abs_self _)
                _ ≤ ∑ i ∈ Finset.range N, |x i| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => abs_nonneg _)
            have hprof : ∀ (x : ℕ → ℝ) (N : ℕ) (p : Menu), profit c x N p ≤ 0 ∨
                ∃ n, 1 ≤ n ∧ n ≤ N ∧ profit c x N p ≤ V x N n - cost c x N n := by
              intro x N p
              have hne : ({n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n}).Nonempty := by
                obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (offered N p) (surplus x N p)
                  ⟨0, Finset.mem_insert_self _ _⟩
                exact ⟨n, hn, hmax⟩
              have hmem := Nat.sInf_mem hne
              have hch : choice x N p = sInf {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p,
                surplus x N p k ≤ surplus x N p n} := rfl
              rw [← hch] at hmem
              unfold profit
              by_cases h0 : choice x N p = 0
              · left; simp [h0]
              · right
                have h1 := hmem.1
                have h2 := hmem.2 0 (Finset.mem_insert_self _ _)
                have hV0 : surplus x N p 0 = 0 := by simp [surplus, V, topSet, price]
                simp only [offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at h1
                rcases h1 with h1 | h1
                · exact absurd h1 h0
                refine ⟨choice x N p, h1.1.1, h1.1.2, ?_⟩
                simp only [h0, if_false]
                simp only [surplus] at h2 hV0
                linarith
            have hgrid : ∀ (N K : ℕ), 0 < K → ∀ n, 1 ≤ n → n ≤ N → ∃ k < K,
                ⌊(N:ℝ) * ((k:ℝ) / K)⌋₊ ≤ n ∧ n ≤ ⌊(N:ℝ) * (((k+1 : ℕ):ℝ) / K)⌋₊ := by
              intro N K hK n hn1 hnN
              have hKr : (K:ℝ) ≠ 0 := by positivity
              have hex : ∃ j : ℕ, n ≤ ⌊(N:ℝ) * ((j:ℝ) / K)⌋₊ :=
                ⟨K, by rw [div_self hKr, mul_one, Nat.floor_natCast]; exact hnN⟩
              classical
              have hjK : Nat.find hex ≤ K :=
                Nat.find_min' hex (by rw [div_self hKr, mul_one, Nat.floor_natCast]; exact hnN)
              have hj0 : Nat.find hex ≠ 0 := by
                intro h
                have := Nat.find_spec hex
                rw [h] at this
                simp at this; omega
              obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
              have hspec := Nat.find_spec hex
              rw [hk] at hspec
              have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
              refine ⟨k, by omega, by push Not at hmin; omega, hspec⟩
            -- cost uniform continuity and grid
            obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
              (isCompact_Icc.uniformContinuousOn_of_continuous hgc) (ε/4) (by linarith)
            obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hδ
            set K := K0 + 1 with hKdef
            have hKpos : 0 < K := Nat.succ_pos _
            have hKr : (0:ℝ) < K := by exact_mod_cast hKpos
            have hKinv : 1 / (K:ℝ) < δ := by rw [hKdef]; push_cast; exact hK0
            set tt : ℕ → ℝ := fun k => (k:ℝ) / K with htt
            have htt_mem : ∀ k, k ≤ K → tt k ∈ Set.Icc (0:ℝ) 1 := by
              intro k hk
              refine ⟨by positivity, ?_⟩
              rw [htt]; dsimp only; rw [div_le_one hKr]; exact_mod_cast hk
            set g : ℝ → ℝ := fun s => Vlim (productLaw κ ρ) s - mixtureCost κ ρ s with hg
            have hgt : g t = Vlim (productLaw κ ρ) t - mixtureCost κ ρ t := rfl
            have hg0 : 0 ≤ g t := by
              have h1 := ht.2 0 ⟨le_refl _, zero_le_one⟩
              have h0 : g 0 = 0 := by simp [hg, Vlim, mixtureCost]
              linarith
            have hgstep : ∀ k < K, Vlim (productLaw κ ρ) (tt (k+1)) - mixtureCost κ ρ (tt k) ≤ g t + ε/4 := by
              intro k hk
              have h1 := ht.2 (tt (k+1)) (htt_mem _ (by omega))
              have hd : dist (tt (k+1)) (tt k) < δ := by
                rw [Real.dist_eq]
                have : tt (k+1) - tt k = 1 / K := by rw [htt]; dsimp only; push_cast; ring
                rw [this, abs_of_pos (by positivity)]; exact hKinv
              have h2 := hUC (tt (k+1)) (htt_mem _ (by omega)) (tt k) (htt_mem _ (by omega)) hd
              rw [Real.dist_eq] at h2
              have h3 := (abs_lt.1 h2).2
              simp only [hg] at h1
              linarith
            -- truncation
            have hcontT : ∀ m : ℝ, Continuous fun z : ℝ => max (|z| - m) 0 := fun m => by fun_prop
            have hTlim : Tendsto (fun m : ℕ => ∫ z, max (|z| - m) 0 ∂ρ) atTop (𝓝 0) := by
              have h := tendsto_integral_of_dominated_convergence (μ := ρ)
                (F := fun (m:ℕ) (z:ℝ) => max (|z| - m) 0) (f := fun _ => (0:ℝ)) (fun z => |z|)
                (fun m => (hcontT m).aestronglyMeasurable) (by simpa using hρ1.abs)
                (fun m => Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                  have := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
                  exact max_le (by linarith) (abs_nonneg z))
                (Eventually.of_forall fun z => tendsto_const_nhds.congr' (by
                  filter_upwards [eventually_ge_atTop ⌈|z|⌉₊] with m hm
                  have h1 := Nat.le_ceil |z|
                  have h2 : (⌈|z|⌉₊:ℝ) ≤ m := by exact_mod_cast hm
                  exact (max_eq_right (by linarith)).symm))
              simpa using h
            obtain ⟨m0, hm0⟩ := (hTlim.eventually (eventually_lt_nhds
              (show (0:ℝ) < ε / (4 * (B + 1)) by positivity))).exists
            set T := ∫ z, max (|z| - (m0:ℝ)) 0 ∂ρ with hTdef
            have hT0 : 0 ≤ T := integral_nonneg (fun z => le_max_right _ _)
            have hBT : B * T ≤ ε / 4 := by
              have h1 : (B + 1) * T < ε / 4 := by
                calc (B + 1) * T < (B + 1) * (ε / (4 * (B + 1))) := mul_lt_mul_of_pos_left hm0 (by linarith)
                  _ = ε / 4 := by field_simp
              nlinarith
            have hZint : ∀ i, Integrable (Z i) P := by
              intro i
              have h := hρ1
              rw [← hZlaw i] at h
              exact (integrable_map_measure aestronglyMeasurable_id (hZm i).aemeasurable).1 h
            have hTi : ∀ i, ∫ ω, max (|Z i ω| - (m0:ℝ)) 0 ∂P = T := by
              intro i
              rw [hTdef, ← hZlaw i, integral_map (hZm i).aemeasurable (hcontT _).aestronglyMeasurable]
            have hmaxint : ∀ i, Integrable (fun ω => max (|Z i ω| - (m0:ℝ)) 0) P := by
              intro i
              refine (hZint i).abs.mono' ((hcontT _).measurable.comp (hZm i)).aestronglyMeasurable
                (Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              have := (Nat.cast_nonneg m0 : (0:ℝ) ≤ m0)
              exact max_le (by linarith) (abs_nonneg _)
            have hZnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Z i ω := by
              rw [ae_all_iff]; intro i
              have h : P (Z i ⁻¹' Set.Iio 0) = 0 := by
                rw [← Measure.map_apply (hZm i) measurableSet_Iio, hZlaw i, hρ0]
              rw [ae_iff]
              have : {ω | ¬ 0 ≤ Z i ω} = Z i ⁻¹' Set.Iio 0 := by ext ω; simp [not_le]
              rw [this]; exact h
            have hmV : ∀ N n, Measurable (fun ω => V (fun i => c i * Z i ω) N n) := fun N n =>
              hmeasV (fun i ω => c i * Z i ω) (fun i => measurable_const.mul (hZm i)) N n
            have hmC : ∀ N n, Measurable (fun ω => cost c (fun i => c i * Z i ω) N n) := fun N n =>
              hmeasV (fun i _ => c i) (fun i => measurable_const) N n
            set η := ε / 8 with hη
            have hηpos : 0 < η := by positivity
            set bad : ℕ → ENNReal := fun N => ∑ k ∈ Finset.range K,
               (P {ω | η ≤ dist (Vbar (fun i => c i * Z i ω) N (tt (k+1))) (Vlim (productLaw κ ρ) (tt (k+1)))} +
                P {ω | η ≤ dist (cbar c (fun i => c i * Z i ω) N (tt k)) (mixtureCost κ ρ (tt k))}) with hbaddef
            have hbad : Tendsto bad atTop (𝓝 0) := by
              have : (0:ENNReal) = ∑ k ∈ Finset.range K, (0 + 0) := by simp
              rw [this]
              apply tendsto_finsetSum
              intro k hk
              have hk' : k < K := Finset.mem_range.1 hk
              exact (tendstoInMeasure_iff_dist.1 (hVbar (tt (k+1)) (htt_mem _ (by omega))) η hηpos).add
                (tendstoInMeasure_iff_dist.1 (hcbar (tt k) (htt_mem _ (by omega))) η hηpos)
            set δ' := ε / (4 * (B * m0 + 1)) with hδ'
            have hBm : 0 ≤ B * (m0:ℝ) := mul_nonneg hB0 (Nat.cast_nonneg _)
            have hδ'pos : 0 < δ' := by positivity
            filter_upwards [(tendsto_order.1 hbad).2 _ (ENNReal.ofReal_pos.2 hδ'pos), eventually_ge_atTop 1]
              with N hN hN1
            have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
            have hNpos : (0:ℝ) < N := by linarith
            have : Nonempty {p : Menu // IsBSPMenu p} := ⟨⟨fun _ => ⊤, fun n r h => by simp at h⟩⟩
            apply ciSup_le
            rintro ⟨p, hp⟩
            set f : ℕ → Ω → ℝ := fun k ω => V (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊ -
              cost c (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt k⌋₊ with hf
            set W : Ω → ℝ := fun ω => max 0 ((Finset.range (K0 + 1)).sup' Finset.nonempty_range_add_one
              (fun k => f k ω)) with hW
            have hWm : Measurable W :=
              measurable_const.max (Finset.measurable_range_sup'' (fun k _ => (hmV N _).sub (hmC N _)))
            have hle : ∀ᵐ ω ∂P, profit c (fun i => c i * Z i ω) N p ≤ W ω := by
              filter_upwards [hZnn] with ω hω
              have hx : ∀ i, 0 ≤ c i * Z i ω := fun i => mul_nonneg (hcnn i).1 (hω i)
              rcases hprof (fun i => c i * Z i ω) N p with h | ⟨n, hn1, hnN, h⟩
              · exact le_trans h (le_max_left _ _)
              · obtain ⟨k, hk, hk1, hk2⟩ := hgrid N K hKpos n hn1 hnN
                refine le_trans h (le_trans ?_ (le_max_right _ _))
                refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) (Finset.mem_range.2 hk))
                have h1 := hVmono (fun i => c i * Z i ω) N n _ hx hk2
                have h2 := hcmono (fun i => c i * Z i ω) N _ n hk1
                simp only [hf]
                linarith
            have hWle : ∀ ω, W ω ≤ B * ∑ i ∈ Finset.range N, |Z i ω| := by
              intro ω
              have hS : 0 ≤ B * ∑ i ∈ Finset.range N, |Z i ω| :=
                mul_nonneg hB0 (Finset.sum_nonneg fun i _ => abs_nonneg _)
              refine max_le hS (Finset.sup'_le _ _ fun k _ => ?_)
              have h1 := hVle (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊
              have h2 := hcost0 (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt k⌋₊
              have h3 : ∑ i ∈ Finset.range N, |c i * Z i ω| ≤ B * ∑ i ∈ Finset.range N, |Z i ω| := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (hcnn i).1]
                exact mul_le_mul_of_nonneg_right (hcnn i).2 (abs_nonneg _)
              simp only [hf]
              linarith
            have hWint : Integrable W P := by
              refine Integrable.mono' ((integrable_finsetSum (Finset.range N) fun i _ => (hZint i).abs).const_mul B)
                hWm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
              exact hWle ω
            have hEP : expProfit P (fun i ω => c i * Z i ω) c N p ≤ ∫ ω, W ω ∂P := by
              simp only [expProfit]
              by_cases hint : Integrable (fun ω => profit c (fun n => c n * Z n ω) N p) P
              · exact integral_mono_ae hint hWint hle
              · rw [integral_undef hint]; exact integral_nonneg fun ω => le_max_left _ _
            set G : Set Ω := {ω | ∀ k ∈ Finset.range K,
              dist (Vbar (fun i => c i * Z i ω) N (tt (k+1))) (Vlim (productLaw κ ρ) (tt (k+1))) < η ∧
              dist (cbar c (fun i => c i * Z i ω) N (tt k)) (mixtureCost κ ρ (tt k)) < η} with hG
            have hGm : MeasurableSet G := by
              have hGeq : G = ⋂ k ∈ Finset.range K,
                  ({ω | dist (Vbar (fun i => c i * Z i ω) N (tt (k+1))) (Vlim (productLaw κ ρ) (tt (k+1))) < η} ∩
                   {ω | dist (cbar c (fun i => c i * Z i ω) N (tt k)) (mixtureCost κ ρ (tt k)) < η}) := by
                ext ω; simp only [hG, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
              rw [hGeq]
              refine Finset.measurableSet_biInter _ fun k _ =>
                (measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)
              · exact ((hmV N _).div_const _).dist measurable_const
              · exact ((hmC N _).div_const _).dist measurable_const
            have hGc : P Gᶜ ≤ bad N := by
              have hsub : Gᶜ ⊆ ⋃ k ∈ Finset.range K,
                  ({ω | η ≤ dist (Vbar (fun i => c i * Z i ω) N (tt (k+1))) (Vlim (productLaw κ ρ) (tt (k+1)))} ∪
                   {ω | η ≤ dist (cbar c (fun i => c i * Z i ω) N (tt k)) (mixtureCost κ ρ (tt k))}) := by
                intro ω hω
                simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hω
                obtain ⟨k, hk, h⟩ := hω
                simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
                exact ⟨k, hk, h⟩
              exact le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _)
                (Finset.sum_le_sum fun k _ => measure_union_le _ _))
            have hreal : P.real Gᶜ ≤ δ' :=
              ENNReal.toReal_le_of_le_ofReal hδ'pos.le (le_trans hGc hN.le)
            set R : Ω → ℝ := fun ω => (N:ℝ) * (g t + ε/2) + Gᶜ.indicator (fun _ => B * N * m0) ω +
              B * ∑ i ∈ Finset.range N, max (|Z i ω| - (m0:ℝ)) 0 with hR
            have hWR : ∀ ω, W ω ≤ R ω := by
              intro ω
              have hg2 : 0 ≤ (N:ℝ) * (g t + ε/2) := mul_nonneg hNpos.le (by linarith)
              have hsum0 : 0 ≤ B * ∑ i ∈ Finset.range N, max (|Z i ω| - (m0:ℝ)) 0 :=
                mul_nonneg hB0 (Finset.sum_nonneg fun i _ => le_max_right _ _)
              by_cases hωG : ω ∈ G
              · have hind : Gᶜ.indicator (fun _ => B * N * m0) ω = 0 :=
                  Set.indicator_of_notMem (by simpa using hωG) _
                simp only [hR, hind]
                refine le_trans ?_ (by linarith : (N:ℝ) * (g t + ε/2) ≤ _)
                refine max_le hg2 (Finset.sup'_le _ _ fun k hk => ?_)
                obtain ⟨h1, h2⟩ := hωG k hk
                rw [Real.dist_eq] at h1 h2
                have a1 := (abs_lt.1 h1).2
                have a2 := (abs_lt.1 h2).1
                simp only [Vbar, cbar] at a1 a2
                have hs := hgstep k (Finset.mem_range.1 hk)
                have key : V (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊ / N -
                    cost c (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt k⌋₊ / N ≤ g t + ε/2 := by linarith
                have e : f k ω = N * (V (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊ / N -
                    cost c (fun i => c i * Z i ω) N ⌊(N:ℝ) * tt k⌋₊ / N) := by
                  simp only [hf]; field_simp
                rw [e]
                exact mul_le_mul_of_nonneg_left key hNpos.le
              · have hind : Gᶜ.indicator (fun _ => B * N * m0) ω = B * N * m0 := Set.indicator_of_mem hωG _
                simp only [hR, hind]
                have h1 := hWle ω
                have h2 : ∑ i ∈ Finset.range N, |Z i ω| ≤
                    ∑ i ∈ Finset.range N, ((m0:ℝ) + max (|Z i ω| - m0) 0) :=
                  Finset.sum_le_sum fun i _ => by have := le_max_left (|Z i ω| - m0) 0; linarith
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
                have h3 := mul_le_mul_of_nonneg_left h2 hB0
                nlinarith
            have i1 : Integrable (fun _ : Ω => (N:ℝ) * (g t + ε/2)) P := integrable_const _
            have i2 : Integrable (Gᶜ.indicator (fun _ => B * (N:ℝ) * m0)) P :=
              (integrable_const _).indicator hGm.compl
            have i3 : Integrable (fun ω => B * ∑ i ∈ Finset.range N, max (|Z i ω| - (m0:ℝ)) 0) P :=
              (integrable_finsetSum (Finset.range N) fun i _ => hmaxint i).const_mul B
            have hRint : Integrable R P := (i1.add i2).add i3
            have hI : ∫ ω, R ω ∂P = (N:ℝ) * (g t + ε/2) + P.real Gᶜ * (B * N * m0) + B * (N * T) := by
              have e3 : ∫ ω, B * ∑ i ∈ Finset.range N, max (|Z i ω| - (m0:ℝ)) 0 ∂P = B * (N * T) := by
                rw [integral_const_mul, integral_finsetSum _ (fun i _ => hmaxint i)]
                simp [hTi]
              have i12 : Integrable (fun ω => (N:ℝ) * (g t + ε/2) + Gᶜ.indicator (fun _ => B * (N:ℝ) * m0) ω) P :=
                i1.add i2
              simp only [hR]
              rw [integral_add i12 i3, integral_add i1 i2, e3, integral_indicator_const _ hGm.compl]
              simp
            have hq1 : P.real Gᶜ * (B * m0) ≤ ε / 4 := by
              calc P.real Gᶜ * (B * m0) ≤ δ' * (B * m0) := mul_le_mul_of_nonneg_right hreal hBm
                _ ≤ δ' * (B * m0 + 1) := by nlinarith
                _ = ε / 4 := by rw [hδ']; field_simp
            have hWI := integral_mono hWint hRint hWR
            rw [hI] at hWI
            have h4 : P.real Gᶜ * (B * N * m0) = N * (P.real Gᶜ * (B * m0)) := by ring
            have h5 : B * (N * T) = N * (B * T) := by ring
            have h6 := mul_le_mul_of_nonneg_left hq1 hNpos.le
            have h7 := mul_le_mul_of_nonneg_left hBT hNpos.le
            rw [← hgt]
            nlinarith
          have hE2 : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < Vlim (productLaw κ ρ) t - mixtureCost κ ρ t →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
              N * (Vlim (productLaw κ ρ) t - mixtureCost κ ρ t - ε) ≤ optProfit P (fun i ω => c i * Z i ω) c N := by
            intro t ht0 ht1 hpos
            have hprofle : ∀ (x : ℕ → ℝ) (N : ℕ) (p : Menu), profit c x N p ≤ ∑ i ∈ Finset.range N, |x i| := by
              intro x N p
              have hne : ({n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n}).Nonempty := by
                obtain ⟨n, hn, hmax⟩ := (offered N p).exists_max_image (surplus x N p) ⟨0, Finset.mem_insert_self _ _⟩
                exact ⟨n, hn, hmax⟩
              have hmem := Nat.sInf_mem hne
              have h0 : surplus x N p 0 = 0 := by simp [surplus, V, topSet, price]
              have hs := hmem.2 0 (Finset.mem_insert_self _ _)
              rw [h0] at hs
              have hV : ∀ n, V x N n ≤ ∑ i ∈ Finset.range N, |x i| := by
                intro n
                unfold V
                calc ∑ i ∈ topSet x N n, x i ≤ ∑ i ∈ topSet x N n, |x i| := Finset.sum_le_sum (fun i _ => le_abs_self _)
                  _ ≤ ∑ i ∈ Finset.range N, |x i| :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => abs_nonneg _)
              have hC : ∀ n, 0 ≤ cost c x N n := fun n => Finset.sum_nonneg (fun i _ => (hcnn i).1)
              unfold profit
              split_ifs with hch
              · exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
              · have : choice x N p = sInf {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n} := rfl
                rw [← this] at hs
                unfold surplus at hs
                linarith [hV (choice x N p), hC (choice x N p)]
            have hprofeq : ∀ (x : ℕ → ℝ) (N m : ℕ) (pr : ℝ), 1 ≤ m → m ≤ N →
                profit c x N (singleSizeMenu m pr) = if pr < V x N m then pr - cost c x N m else 0 := by
              intro x N m pr hm1 hmN
              set p := singleSizeMenu m pr with hp
              have hoff : ∀ k, k ∈ offered N p ↔ k = 0 ∨ k = m := by
                intro k
                simp only [offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, hp, singleSizeMenu]
                constructor
                · rintro (h | ⟨_, h⟩)
                  · exact Or.inl h
                  · right; by_contra hk; simp [hk] at h
                · rintro (h | h)
                  · exact Or.inl h
                  · right; subst h; exact ⟨⟨hm1, hmN⟩, by simp⟩
              have hm0 : m ≠ 0 := by omega
              have h0 : surplus x N p 0 = 0 := by simp [surplus, V, topSet, price]
              have hsm : surplus x N p m = V x N m - pr := by
                simp [surplus, price, hm0, hp, singleSizeMenu]
              have hch : choice x N p = if pr < V x N m then m else 0 := by
                unfold choice
                split_ifs with h
                · have hmA : m ∈ {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n} := by
                    refine ⟨(hoff m).2 (Or.inr rfl), fun k hk => ?_⟩
                    rcases (hoff k).1 hk with rfl | rfl
                    · rw [h0, hsm]; linarith
                    · exact le_rfl
                  apply le_antisymm (Nat.sInf_le hmA)
                  apply le_csInf ⟨m, hmA⟩
                  intro n hn
                  rcases (hoff n).1 hn.1 with rfl | rfl
                  · have := hn.2 m ((hoff m).2 (Or.inr rfl))
                    rw [h0, hsm] at this; linarith
                  · exact le_rfl
                · have h0A : 0 ∈ {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n} := by
                    refine ⟨(hoff 0).2 (Or.inl rfl), fun k hk => ?_⟩
                    rcases (hoff k).1 hk with rfl | rfl
                    · exact le_rfl
                    · rw [h0, hsm]; linarith
                  exact Nat.le_zero.1 (Nat.sInf_le h0A)
              unfold profit
              rw [hch]
              split_ifs with h1 h2 <;> simp_all [price, singleSizeMenu]
            have hZint : ∀ i, Integrable (Z i) P := by
              intro i
              have h1 : Integrable id (Measure.map (Z i) P) := by rw [hZlaw i]; exact hρ1
              exact (integrable_map_measure measurable_id.aestronglyMeasurable (hZm i).aemeasurable).1 h1
            have hbdd : ∀ N : ℕ, BddAbove (Set.range (fun p : {p : Menu // IsBSPMenu p} =>
                expProfit P (fun i ω => c i * Z i ω) c N p.1)) := by
              intro N
              have hSint : Integrable (fun ω => ∑ i ∈ Finset.range N, |c i * Z i ω|) P :=
                integrable_finset_sum _ (fun i _ => ((hZint i).const_mul (c i)).abs)
              refine ⟨∫ ω, ∑ i ∈ Finset.range N, |c i * Z i ω| ∂P, ?_⟩
              rintro _ ⟨p, rfl⟩
              unfold expProfit
              by_cases hi : Integrable (fun ω => profit c (fun n => c n * Z n ω) N p.1) P
              · exact integral_mono hi hSint (fun ω => hprofle _ N p.1)
              · dsimp only
                rw [integral_undef hi]
                exact integral_nonneg (fun ω => Finset.sum_nonneg (fun i _ => abs_nonneg _))
            have hcost0 : 0 ≤ mixtureCost κ ρ t := by
              by_contra hneg
              push Not at hneg
              have h := (tendstoInMeasure_iff_dist.1 (hcbar t ⟨ht0.le, ht1⟩)) (-mixtureCost κ ρ t) (by linarith)
              have huniv : ∀ N : ℕ, P {ω | -mixtureCost κ ρ t ≤ dist (cbar c (fun i => c i * Z i ω) N t) (mixtureCost κ ρ t)} = 1 := by
                intro N
                have : {ω | -mixtureCost κ ρ t ≤ dist (cbar c (fun i => c i * Z i ω) N t) (mixtureCost κ ρ t)} = Set.univ := by
                  ext ω
                  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
                  have hcb : 0 ≤ cbar c (fun i => c i * Z i ω) N t :=
                    div_nonneg (Finset.sum_nonneg (fun i _ => (hcnn i).1)) (Nat.cast_nonneg _)
                  rw [Real.dist_eq]
                  exact le_trans (by linarith) (le_abs_self _)
                rw [this, measure_univ]
              simp only [huniv] at h
              exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
            set g := Vlim (productLaw κ ρ) t - mixtureCost κ ρ t with hg
            suffices key : ∀ ε : ℝ, 0 < ε → ε ≤ g → ∀ᶠ N : ℕ in atTop,
                N * (g - ε) ≤ optProfit P (fun i ω => c i * Z i ω) c N by
              intro ε hε
              filter_upwards [key (min ε g) (lt_min hε hpos) (min_le_right _ _)] with N hN
              refine le_trans ?_ hN
              exact mul_le_mul_of_nonneg_left (by linarith [min_le_left ε g]) (Nat.cast_nonneg _)
            intro ε hε hεg
            set Mx := max M Mc with hMxdef
            have hMx0 : 0 ≤ Mx := le_trans hM0 (le_max_left _ _)
            set δ := ε / 4 with hδdef
            have hδ : 0 < δ := by positivity
            set Vt := Vlim (productLaw κ ρ) t with hVt
            set Ct := mixtureCost κ ρ t with hCt
            set K := g - 2 * δ + Mx with hK
            have hKpos : 0 < K := by rw [hK]; linarith
            set η := δ / K with hη
            have hηpos : 0 < η := div_pos hδ hKpos
            have hKη : K * η = δ := by rw [hη]; field_simp
            have hconv := ((tendstoInMeasure_iff_dist.1 (hVbar t ⟨ht0.le, ht1⟩)) δ hδ).add ((tendstoInMeasure_iff_dist.1 (hcbar t ⟨ht0.le, ht1⟩)) δ hδ)
            rw [add_zero] at hconv
            have hev := (tendsto_order.1 hconv).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hηpos)
            filter_upwards [hev, eventually_ge_atTop (⌈1 / t⌉₊ + 1)] with N hN hNbig
            have hN1 : (1:ℝ) ≤ N := by
              have : 1 ≤ N := by omega
              exact_mod_cast this
            have hNpos : (0:ℝ) < N := by linarith
            set m := ⌊(N:ℝ) * t⌋₊ with hm
            have hm1 : 1 ≤ m := by
              rw [hm, Nat.one_le_floor_iff]
              have h1 : 1 / t ≤ (⌈1 / t⌉₊ : ℝ) := Nat.le_ceil _
              have h2 : ((⌈1 / t⌉₊ : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hNbig
              have h3 : 1 / t * t = 1 := by field_simp
              nlinarith
            have hmN : m ≤ N := by
              rw [hm]
              apply Nat.floor_le_of_le
              nlinarith
            set pr := (N:ℝ) * (Vt - δ) with hprdef
            have hpr0 : 0 ≤ pr := mul_nonneg hNpos.le (by rw [hVt]; linarith)
            have hBSP : IsBSPMenu (singleSizeMenu m pr) := by
              intro n r hr
              unfold singleSizeMenu at hr
              split_ifs at hr
              · rw [← WithTop.coe_eq_coe.1 hr]; exact hpr0
              · exact absurd hr WithTop.top_ne_coe
            set x : Ω → ℕ → ℝ := fun ω i => c i * Z i ω with hx
            have hVm : Measurable (fun ω => V (x ω) N m) := hmeasV (fun i ω => c i * Z i ω)
              (fun i => measurable_const.mul (hZm i)) N m
            have hCm : Measurable (fun ω => cost c (x ω) N m) := hmeasV (fun i _ => c i)
              (fun i => measurable_const) N m
            set f : Ω → ℝ := fun ω => if pr < V (x ω) N m then pr - cost c (x ω) N m else 0 with hf
            have hcostle : ∀ ω, cost c (x ω) N m ≤ N * Mx := by
              intro ω
              calc cost c (x ω) N m ≤ ∑ i ∈ Finset.range N, c i :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => (hcnn i).1)
                _ ≤ ∑ i ∈ Finset.range N, Mx := Finset.sum_le_sum (fun i _ => (hcnn i).2)
                _ = N * Mx := by simp
            have hcost0' : ∀ ω, 0 ≤ cost c (x ω) N m := fun ω => Finset.sum_nonneg (fun i _ => (hcnn i).1)
            have hfm : Measurable f := Measurable.ite (measurableSet_lt measurable_const hVm)
              (measurable_const.sub hCm) measurable_const
            have hfint : Integrable f P := by
              refine ⟨hfm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := pr + N * Mx) (ae_of_all _ (fun ω => ?_))⟩
              rw [Real.norm_eq_abs, hf]
              dsimp only
              split_ifs
              · rw [abs_le]; constructor <;> linarith [hcostle ω, hcost0' ω]
              · rw [abs_zero]; nlinarith
            set bad := {ω | ¬ (Vt - δ < V (x ω) N m / N ∧ cost c (x ω) N m / N < Ct + δ)} with hbad
            have hbadm : MeasurableSet bad :=
              ((measurableSet_lt measurable_const (hVm.div_const _)).inter
                (measurableSet_lt (hCm.div_const _) measurable_const)).compl
            have hlow : ∀ ω, N * (g - 2 * δ) - N * K * bad.indicator 1 ω ≤ f ω := by
              intro ω
              by_cases hb : ω ∈ bad
              · rw [Set.indicator_of_mem hb, Pi.one_apply, hK, hf]
                dsimp only
                split_ifs
                · nlinarith [hcostle ω]
                · nlinarith
              · rw [Set.indicator_of_notMem hb, mul_zero, sub_zero]
                simp only [hbad, Set.mem_setOf_eq, not_not] at hb
                obtain ⟨h1, h2⟩ := hb
                rw [lt_div_iff₀ hNpos] at h1
                rw [div_lt_iff₀ hNpos] at h2
                have hlt : pr < V (x ω) N m := by rw [hprdef]; linarith
                rw [hf]; dsimp only; rw [if_pos hlt, hprdef, hg]
                nlinarith
            have hbadle : P bad ≤ P {ω | δ ≤ dist (Vbar (fun i => c i * Z i ω) N t) Vt} +
                P {ω | δ ≤ dist (cbar c (fun i => c i * Z i ω) N t) Ct} := by
              refine le_trans (measure_mono ?_) (measure_union_le _ _)
              intro ω hω
              simp only [hbad, Set.mem_setOf_eq, not_and_or, not_lt] at hω
              simp only [Set.mem_union, Set.mem_setOf_eq, Real.dist_eq]
              rcases hω with h | h
              · left
                have : Vbar (fun i => c i * Z i ω) N t = V (x ω) N m / N := rfl
                rw [this, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
              · right
                have : cbar c (fun i => c i * Z i ω) N t = cost c (x ω) N m / N := rfl
                rw [this]; exact le_trans (by linarith) (le_abs_self _)
            have hPbad : P.real bad ≤ η := by
              apply ENNReal.toReal_le_of_le_ofReal hηpos.le
              exact le_trans hbadle hN.le
            have hI : Integrable (fun ω => (N:ℝ) * K * bad.indicator (1 : Ω → ℝ) ω) P :=
              ((integrable_const (1:ℝ)).indicator hbadm).const_mul _
            have hint2 : ∫ ω, (N * (g - 2 * δ) - N * K * bad.indicator 1 ω) ∂P = N * (g - 2 * δ) - N * K * P.real bad := by
              rw [integral_sub (integrable_const _) hI, integral_const, integral_const_mul, integral_indicator_one hbadm]
              simp
            have hmono : ∫ ω, (N * (g - 2 * δ) - N * K * bad.indicator 1 ω) ∂P ≤ ∫ ω, f ω ∂P :=
              integral_mono ((integrable_const _).sub hI) hfint hlow
            have hexp : expProfit P (fun i ω => c i * Z i ω) c N (singleSizeMenu m pr) = ∫ ω, f ω ∂P := by
              unfold expProfit
              congr 1
              funext ω
              exact hprofeq _ N m pr hm1 hmN
            have hle := le_ciSup (hbdd N) (⟨singleSizeMenu m pr, hBSP⟩ : {p : Menu // IsBSPMenu p})
            have : optProfit P (fun i ω => c i * Z i ω) c N ≥ ∫ ω, f ω ∂P := by
              rw [← hexp]; exact hle
            have hKP : K * P.real bad ≤ δ := by rw [← hKη]; exact mul_le_mul_of_nonneg_left hPbad hKpos.le
            have : N * (K * P.real bad) ≤ N * δ := mul_le_mul_of_nonneg_left hKP hNpos.le
            nlinarith
          refine ⟨hclause1, fun t ht => ⟨hVbar t ht, hcbar t ht⟩, hclause3, ?_⟩
          intro t ht hgpos
          have ht0 : t ≠ 0 := by rintro rfl; simp [mixtureGain] at hgpos
          have htp : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht0)
          have hgeq : mixtureGain κ ρ t = Vlim (productLaw κ ρ) t - mixtureCost κ ρ t := by
            rw [hgainF t ht0, hVH t htp ht.1.2]
          have hup := hE1 t ht
          have hlo := hE2 t htp ht.1.2 (by rw [← hgeq]; exact hgpos)
          rw [← hgeq] at hup hlo
          set g := mixtureGain κ ρ t with hg
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hev := (hup (ε * g / 2) (by positivity)).and ((hlo (ε * g / 2) (by positivity)).and (eventually_ge_atTop 1))
          obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
          refine ⟨N0, fun N hN => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hN0 N hN
          have hNpos : (0:ℝ) < N := by exact_mod_cast h3
          have hden : 0 < (N:ℝ) * g := mul_pos hNpos hgpos
          rw [Real.dist_eq, abs_lt]
          constructor
          · rw [lt_sub_iff_add_lt, lt_div_iff₀ hden]; nlinarith
          · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]; nlinarith
