-- Prove2me | solution 1 for SmallLossGraph.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:06:31.013867+00:00
-- url     : https://prove2.me/submissions/9c3c6b91-124d-4433-8b28-23b940fe2357

import Mathlib

open scoped BigOperators
open MeasureTheory

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (T : ℕ) (x : ℕ → Ω → ℝ)
    (hx_meas : ∀ t, Measurable[ℱ (t + 1)] (x t))
    (hx_range : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    μ {ω | (1 + ε) * Real.log (1 / δ) / ε <
        ∑ t ∈ Finset.range T, x t ω - (1 + ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω}
      ≤ ENNReal.ofReal δ ∧
    μ {ω | (1 + ε) * Real.log (1 / δ) / ε <
        (1 - ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω - ∑ t ∈ Finset.range T, x t ω}
      ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · have htop : (1 : ENNReal) ≤ ENNReal.ofReal δ := ENNReal.one_le_ofReal.mpr hδ1
    exact ⟨((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans htop,
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans htop⟩
  · have hδlt1 : δ < 1 := lt_of_not_ge hδ1
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).mpr hδlt1)
    let η : ℝ := ε / (1 + ε)
    have h1ε : 0 < 1 + ε := by linarith
    have hηpos : 0 < η := div_pos hε h1ε
    have hx_meas0 : ∀ t, Measurable (x t) := fun t => (hx_meas t).mono (ℱ.le (t + 1)) le_rfl
    have hx_int : ∀ t, Integrable (x t) μ := fun t => by
      refine Integrable.of_bound (hx_meas0 t).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hx_range t ω).1], (hx_range t ω).2⟩
    have hm_ae_range : ∀ t, ∀ᵐ ω ∂μ, (μ[x t | ℱ t]) ω ∈ Set.Icc (0 : ℝ) 1 := fun t => by
      have h0 : 0 ≤ᵐ[μ] μ[x t | ℱ t] :=
        condExp_nonneg (Filter.Eventually.of_forall fun ω => (hx_range t ω).1)
      have h1 : μ[x t | ℱ t] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        have hle := condExp_mono (m := ℱ t) (hx_int t) (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun ω => (hx_range t ω).2)
        rwa [condExp_const (ℱ.le t) (1 : ℝ)] at hle
      filter_upwards [h0, h1] with ω h0ω h1ω
      exact ⟨h0ω, h1ω⟩
    let m : ℕ → Ω → ℝ := fun t ω => max 0 (min 1 ((μ[x t | ℱ t]) ω))
    have hm_range : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω => by
      dsimp [m]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hm_smeas : ∀ t, StronglyMeasurable[ℱ t] (m t) := fun t => by
      have hcont : Continuous (fun z : ℝ => max (0 : ℝ) (min (1 : ℝ) z)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact hcont.comp_stronglyMeasurable stronglyMeasurable_condExp
    have hm_meas0 : ∀ t, Measurable (m t) := fun t =>
      (hm_smeas t).measurable.mono (ℱ.le t) le_rfl
    have hm_ae : ∀ t, m t =ᵐ[μ] μ[x t | ℱ t] := fun t => by
      filter_upwards [hm_ae_range t] with ω hω
      dsimp [m]
      rw [min_eq_right hω.2, max_eq_right hω.1]
    have h_supermgf : ∀ (α β : ℝ),
        (∀ u ∈ Set.Icc (0 : ℝ) 1, Real.exp (α * u) ≤ 1 + β * u) →
        (∀ v ∈ Set.Icc (0 : ℝ) 1, (1 + β * v) * Real.exp (-β * v) ≤ 1) →
        ∀ n : ℕ, ∫ ω, Real.exp (∑ t ∈ Finset.range n, (α * x t ω - β * m t ω)) ∂μ ≤ 1 := by
      intro α β hstep_ineq hstep_exp n
      induction n with
      | zero =>
        simp
      | succ n ih =>
        let Z : Ω → ℝ := fun ω => Real.exp (∑ t ∈ Finset.range n, (α * x t ω - β * m t ω))
        let W : Ω → ℝ := fun ω => Z ω * Real.exp (-β * m n ω)
        have hZ_smeas : StronglyMeasurable[ℱ n] Z := by
          have hsum_meas : Measurable[ℱ n]
              (fun ω => ∑ t ∈ Finset.range n, (α * x t ω - β * m t ω)) := by
            refine Finset.measurable_sum _ fun t ht => ?_
            have htn : t < n := Finset.mem_range.mp ht
            have hx_t : Measurable[ℱ n] (x t) := (hx_meas t).mono (ℱ.mono (by omega)) le_rfl
            have hm_t : Measurable[ℱ n] (m t) := (hm_smeas t).measurable.mono (ℱ.mono (by omega)) le_rfl
            exact (hx_t.const_mul α).sub (hm_t.const_mul β)
          exact (Real.continuous_exp.measurable.comp hsum_meas).stronglyMeasurable
        have hW_smeas : StronglyMeasurable[ℱ n] W :=
          hZ_smeas.mul (Real.continuous_exp.measurable.comp
            ((hm_smeas n).measurable.const_mul (-β))).stronglyMeasurable
        have hZ_meas0 : Measurable Z := hZ_smeas.measurable.mono (ℱ.le n) le_rfl
        have hW_meas0 : Measurable W := hW_smeas.measurable.mono (ℱ.le n) le_rfl
        have hZ_bdd : ∀ ω, |Z ω| ≤ Real.exp (n * (|α| + |β|)) := fun ω => by
          rw [abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          calc ∑ t ∈ Finset.range n, (α * x t ω - β * m t ω)
              ≤ ∑ _t ∈ Finset.range n, (|α| + |β|) := by
                refine Finset.sum_le_sum fun t _ => ?_
                have hxbd := hx_range t ω
                have hmbd := hm_range t ω
                have h1 : α * x t ω ≤ |α| := by
                  calc α * x t ω ≤ |α * x t ω| := le_abs_self _
                    _ = |α| * |x t ω| := abs_mul _ _
                    _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hxbd.1], hxbd.2⟩) (abs_nonneg _)
                    _ = |α| := mul_one _
                have h2 : -(β * m t ω) ≤ |β| := by
                  calc -(β * m t ω) ≤ |-(β * m t ω)| := le_abs_self _
                    _ = |β| * |m t ω| := by rw [abs_neg, abs_mul]
                    _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hmbd.1], hmbd.2⟩) (abs_nonneg _)
                    _ = |β| := mul_one _
                linarith
            _ = n * (|α| + |β|) := by simp; ring
        have hW_bdd : ∀ ω, |W ω| ≤ Real.exp (n * (|α| + |β|) + |β|) := fun ω => by
          rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          change Z ω * Real.exp (-β * m n ω) ≤ Real.exp (n * (|α| + |β|) + |β|)
          have h1 : Z ω ≤ Real.exp (n * (|α| + |β|)) := by
            have := hZ_bdd ω
            rwa [abs_of_pos (Real.exp_pos _)] at this
          have h2 : Real.exp (-β * m n ω) ≤ Real.exp |β| := by
            refine Real.exp_le_exp.mpr ?_
            have hmbd := hm_range n ω
            calc -β * m n ω ≤ |-β * m n ω| := le_abs_self _
              _ = |β| * |m n ω| := by rw [abs_mul, abs_neg]
              _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hmbd.1], hmbd.2⟩) (abs_nonneg _)
              _ = |β| := mul_one _
          calc Z ω * Real.exp (-β * m n ω)
              ≤ Real.exp (n * (|α| + |β|)) * Real.exp |β| :=
                mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (n * (|α| + |β|) + |β|) := (Real.exp_add _ _).symm
        have hZ_int : Integrable Z μ :=
          Integrable.of_bound hZ_meas0.aestronglyMeasurable _ (Filter.Eventually.of_forall hZ_bdd)
        have hW_int : Integrable W μ :=
          Integrable.of_bound hW_meas0.aestronglyMeasurable _ (Filter.Eventually.of_forall hW_bdd)
        have hWx_int : Integrable (fun ω => W ω * x n ω) μ := by
          refine Integrable.of_bound (hW_meas0.mul (hx_meas0 n)).aestronglyMeasurable
            (Real.exp (n * (|α| + |β|) + |β|)) (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |W ω| ≤ Real.exp (n * (|α| + |β|) + |β|) := hW_bdd ω
          have h2 : |x n ω| ≤ 1 := abs_le.mpr ⟨by linarith [(hx_range n ω).1], (hx_range n ω).2⟩
          exact (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
        have hWm_int : Integrable (fun ω => W ω * m n ω) μ := by
          refine Integrable.of_bound (hW_meas0.mul (hm_meas0 n)).aestronglyMeasurable
            (Real.exp (n * (|α| + |β|) + |β|)) (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |W ω| ≤ Real.exp (n * (|α| + |β|) + |β|) := hW_bdd ω
          have h2 : |m n ω| ≤ 1 := abs_le.mpr ⟨by linarith [(hm_range n ω).1], (hm_range n ω).2⟩
          exact (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
        have hlhs_int : Integrable
            (fun ω => Real.exp (∑ t ∈ Finset.range (n + 1), (α * x t ω - β * m t ω))) μ := by
          have hmeas : Measurable
              (fun ω => Real.exp (∑ t ∈ Finset.range (n + 1), (α * x t ω - β * m t ω))) :=
            Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun t _ =>
              ((hx_meas0 t).const_mul α).sub ((hm_meas0 t).const_mul β))
          refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp ((n + 1 : ℕ) * (|α| + |β|)))
            (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          calc ∑ t ∈ Finset.range (n + 1), (α * x t ω - β * m t ω)
              ≤ ∑ _t ∈ Finset.range (n + 1), (|α| + |β|) := by
                refine Finset.sum_le_sum fun t _ => ?_
                have hxbd := hx_range t ω
                have hmbd := hm_range t ω
                have h1 : α * x t ω ≤ |α| := by
                  calc α * x t ω ≤ |α * x t ω| := le_abs_self _
                    _ = |α| * |x t ω| := abs_mul _ _
                    _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hxbd.1], hxbd.2⟩) (abs_nonneg _)
                    _ = |α| := mul_one _
                have h2 : -(β * m t ω) ≤ |β| := by
                  calc -(β * m t ω) ≤ |-(β * m t ω)| := le_abs_self _
                    _ = |β| * |m t ω| := by rw [abs_neg, abs_mul]
                    _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hmbd.1], hmbd.2⟩) (abs_nonneg _)
                    _ = |β| := mul_one _
                linarith
            _ = (n + 1 : ℕ) * (|α| + |β|) := by simp; ring
        have hstep_ae : ∫ ω, W ω * x n ω ∂μ = ∫ ω, W ω * m n ω ∂μ := by
          have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ n) hW_smeas hWx_int (hx_int n)
          have hcongr1 : ∫ ω, (W * x n) ω ∂μ = ∫ ω, (W * μ[x n | ℱ n]) ω ∂μ := by
            calc ∫ ω, (W * x n) ω ∂μ
                = ∫ ω, μ[W * x n | ℱ n] ω ∂μ := (integral_condExp (ℱ.le n)).symm
              _ = ∫ ω, (W * μ[x n | ℱ n]) ω ∂μ := integral_congr_ae hpull
          have hcongr2 : ∫ ω, W ω * (μ[x n | ℱ n]) ω ∂μ = ∫ ω, W ω * m n ω ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hm_ae n] with ω hω
            rw [hω]
          exact hcongr1.trans hcongr2
        have hpt1 : ∫ ω, Real.exp (∑ t ∈ Finset.range (n + 1), (α * x t ω - β * m t ω)) ∂μ ≤
            ∫ ω, (W ω + β * (W ω * x n ω)) ∂μ := by
          refine integral_mono hlhs_int (hW_int.add (hWx_int.const_mul β)) fun ω => ?_
          have hWnn : 0 ≤ W ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          calc Real.exp (∑ t ∈ Finset.range (n + 1), (α * x t ω - β * m t ω))
              = Z ω * Real.exp (α * x n ω - β * m n ω) := by
                rw [Finset.sum_range_succ, Real.exp_add]
            _ = W ω * Real.exp (α * x n ω) := by
                dsimp [W]
                rw [sub_eq_add_neg, Real.exp_add]
                ring_nf
            _ ≤ W ω * (1 + β * x n ω) :=
                mul_le_mul_of_nonneg_left (hstep_ineq (x n ω) (hx_range n ω)) hWnn
            _ = W ω + β * (W ω * x n ω) := by ring
        have hlin : ∫ ω, (W ω + β * (W ω * x n ω)) ∂μ = ∫ ω, (W ω + β * (W ω * m n ω)) ∂μ := by
          rw [integral_add hW_int (hWx_int.const_mul β), integral_const_mul, hstep_ae,
            ← integral_const_mul, ← integral_add hW_int (hWm_int.const_mul β)]
        have hpt2 : ∫ ω, (W ω + β * (W ω * m n ω)) ∂μ ≤ ∫ ω, Z ω ∂μ := by
          refine integral_mono (hW_int.add (hWm_int.const_mul β)) hZ_int fun ω => ?_
          have hZnn : 0 ≤ Z ω := (Real.exp_pos _).le
          calc W ω + β * (W ω * m n ω)
              = Z ω * ((1 + β * m n ω) * Real.exp (-β * m n ω)) := by
                dsimp [W]; ring
            _ ≤ Z ω * 1 :=
                mul_le_mul_of_nonneg_left (hstep_exp (m n ω) (hm_range n ω)) hZnn
            _ = Z ω := mul_one _
        exact hpt1.trans (hlin.le.trans (hpt2.trans ih))
    have h_markov : ∀ (D D' : Ω → ℝ),
        Integrable (fun ω => Real.exp (η * D ω)) μ →
        (∫ ω, Real.exp (η * D ω) ∂μ ≤ 1) →
        (D =ᵐ[μ] D') →
        μ {ω | (1 + ε) * Real.log (1 / δ) / ε < D' ω} ≤ ENNReal.ofReal δ := by
      intro D D' hD_int hD_mgf hDeq
      have hL_eq : η * ((1 + ε) * Real.log (1 / δ) / ε) = Real.log (1 / δ) := by
        dsimp [η]; field_simp [hε.ne', h1ε.ne']
      have hmeas_ae : μ {ω | (1 + ε) * Real.log (1 / δ) / ε < D' ω} ≤
          μ {ω | 1 / δ ≤ Real.exp (η * D ω)} := by
        refine measure_mono_ae ?_
        filter_upwards [hDeq] with ω hω
        intro hlt
        change (1 + ε) * Real.log (1 / δ) / ε < D' ω at hlt
        change 1 / δ ≤ Real.exp (η * D ω)
        rw [← hω] at hlt
        have hlt2 : Real.log (1 / δ) < η * D ω := by
          calc Real.log (1 / δ) = η * ((1 + ε) * Real.log (1 / δ) / ε) := hL_eq.symm
            _ < η * D ω := mul_lt_mul_of_pos_left hlt hηpos
        calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (one_div_pos.mpr hδ)).symm
          _ ≤ Real.exp (η * D ω) := Real.exp_le_exp.mpr hlt2.le
      have hcheb : (1 / δ) * μ.real {ω | 1 / δ ≤ Real.exp (η * D ω)} ≤ 1 :=
        (mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos (η * D ω)).le) hD_int (1 / δ)).trans
          hD_mgf
      have hreal_le : μ.real {ω | 1 / δ ≤ Real.exp (η * D ω)} ≤ δ := by
        have hmul := mul_le_mul_of_nonneg_left hcheb hδ.le
        have hcancel : δ * (1 / δ * μ.real {ω | 1 / δ ≤ Real.exp (η * D ω)}) =
            μ.real {ω | 1 / δ ≤ Real.exp (η * D ω)} := by field_simp [hδ.ne']
        linarith
      have hbound : μ {ω | 1 / δ ≤ Real.exp (η * D ω)} ≤ ENNReal.ofReal δ := by
        have hcoe : μ {ω | 1 / δ ≤ Real.exp (η * D ω)} =
            ENNReal.ofReal (μ.real {ω | 1 / δ ≤ Real.exp (η * D ω)}) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        rw [hcoe]
        exact ENNReal.ofReal_le_ofReal hreal_le
      exact hmeas_ae.trans hbound
    refine ⟨?_, ?_⟩
    · -- Conjunct 1: α = η, β = ε
      have hexp_η : Real.exp η ≤ 1 + ε := by
        have h1 : 1 / (1 + ε) ≤ Real.exp (-η) := by
          have hadd : -η + 1 = 1 / (1 + ε) := by dsimp [η]; field_simp [h1ε.ne']; ring
          linarith [Real.add_one_le_exp (-η)]
        rw [Real.exp_neg] at h1
        calc Real.exp η = (Real.exp η)⁻¹⁻¹ := (inv_inv _).symm
          _ ≤ (1 / (1 + ε))⁻¹ := inv_anti₀ (by positivity) h1
          _ = 1 + ε := by rw [one_div, inv_inv]
      have hineq1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.exp (η * u) ≤ 1 + ε * u := fun u hu => by
        have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ η)
          (sub_nonneg.mpr hu.2) hu.1 (by ring : (1 - u) + u = 1)
        simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one] at hcvx
        calc Real.exp (η * u) ≤ (1 - u) * 1 + u * Real.exp η := by simpa [mul_comm] using hcvx
          _ ≤ (1 - u) * 1 + u * (1 + ε) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_η hu.1)
          _ = 1 + ε * u := by ring
      have hexp1 : ∀ v ∈ Set.Icc (0 : ℝ) 1, (1 + ε * v) * Real.exp (-ε * v) ≤ 1 := fun v _ => by
        have hadd : 1 + ε * v ≤ Real.exp (ε * v) := by linarith [Real.add_one_le_exp (ε * v)]
        calc (1 + ε * v) * Real.exp (-ε * v)
            ≤ Real.exp (ε * v) * Real.exp (-ε * v) := mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show ε * v + -ε * v = 0 by ring, Real.exp_zero]
      let D : Ω → ℝ := fun ω => ∑ t ∈ Finset.range T, x t ω - (1 + ε) * ∑ t ∈ Finset.range T, m t ω
      let D' : Ω → ℝ := fun ω =>
        ∑ t ∈ Finset.range T, x t ω - (1 + ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω
      have hD_sum_eq : ∀ ω, η * D ω = ∑ t ∈ Finset.range T, (η * x t ω - ε * m t ω) := fun ω => by
        dsimp [D, η]
        rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp [h1ε.ne']
      have hD_mgf : ∫ ω, Real.exp (η * D ω) ∂μ ≤ 1 := by
        simp_rw [hD_sum_eq]
        exact h_supermgf η ε hineq1 hexp1 T
      have hD_int : Integrable (fun ω => Real.exp (η * D ω)) μ := by
        have hmeas : Measurable (fun ω => Real.exp (η * D ω)) :=
          Real.continuous_exp.measurable.comp
            (((Finset.measurable_sum _ fun t _ => hx_meas0 t).sub
              ((Finset.measurable_sum _ fun t _ => hm_meas0 t).const_mul (1 + ε))).const_mul η)
        refine Integrable.of_bound hmeas.aestronglyMeasurable
          (Real.exp (η * (T + (1 + ε) * T))) (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hηpos.le)
        dsimp [D]
        have h1 : ∑ t ∈ Finset.range T, x t ω ≤ T := by
          calc ∑ t ∈ Finset.range T, x t ω ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
                Finset.sum_le_sum fun t _ => (hx_range t ω).2
            _ = T := by simp
        have h2 : 0 ≤ ∑ t ∈ Finset.range T, m t ω :=
          Finset.sum_nonneg fun t _ => (hm_range t ω).1
        nlinarith
      have hDeq : D =ᵐ[μ] D' := by
        have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T, m t ω = (μ[x t | ℱ t]) ω :=
          (Filter.eventually_all_finset (Finset.range T)).mpr fun t _ => hm_ae t
        filter_upwards [hall] with ω hω
        dsimp [D, D']
        rw [Finset.sum_congr rfl hω]
      exact h_markov D D' hD_int hD_mgf hDeq
    · -- Conjunct 2
      by_cases hε1 : 1 ≤ ε
      · have hnull : μ {ω | (1 + ε) * Real.log (1 / δ) / ε <
            (1 - ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω - ∑ t ∈ Finset.range T, x t ω} = 0 := by
          have hsub_empty : μ {ω | (1 + ε) * Real.log (1 / δ) / ε <
              (1 - ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω - ∑ t ∈ Finset.range T, x t ω} ≤
              μ (∅ : Set Ω) := by
            refine measure_mono_ae ?_
            have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T, (μ[x t | ℱ t]) ω ∈ Set.Icc (0 : ℝ) 1 :=
              (Filter.eventually_all_finset (Finset.range T)).mpr fun t _ => hm_ae_range t
            filter_upwards [hall] with ω hω
            intro hlt
            change (1 + ε) * Real.log (1 / δ) / ε <
              (1 - ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω - ∑ t ∈ Finset.range T, x t ω at hlt
            exfalso
            have h1 : 0 ≤ ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω :=
              Finset.sum_nonneg fun t ht => (hω t ht).1
            have h2 : 0 ≤ ∑ t ∈ Finset.range T, x t ω :=
              Finset.sum_nonneg fun t _ => (hx_range t ω).1
            have h3 : (1 - ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) h1
            have hLpos : 0 < (1 + ε) * Real.log (1 / δ) / ε := by positivity
            linarith
          rw [measure_empty] at hsub_empty
          exact le_antisymm hsub_empty zero_le
        rw [hnull]; exact zero_le
      · have hεlt1 : ε < 1 := lt_of_not_ge hε1
        let α := -η
        let β := -η * (1 - ε)
        have hexp_negη : Real.exp α ≤ 1 + β := by
          have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
          have h1η : 1 + η = (1 + 2 * ε) / (1 + ε) := by dsimp [η]; field_simp [h1ε.ne']; ring
          have hinv : Real.exp (-η) ≤ (1 + ε) / (1 + 2 * ε) := by
            rw [Real.exp_neg]
            calc (Real.exp η)⁻¹ ≤ ((1 + 2 * ε) / (1 + ε))⁻¹ :=
                  inv_anti₀ (by positivity) (by rwa [← h1η])
              _ = (1 + ε) / (1 + 2 * ε) := inv_div _ _
          have halg : (1 + ε) / (1 + 2 * ε) ≤ 1 + β := by
            have h1β : 1 + β = (1 + ε ^ 2) / (1 + ε) := by dsimp [β, η]; field_simp [h1ε.ne']; ring
            rw [h1β, div_le_div_iff₀ (by positivity) h1ε]
            nlinarith
          exact hinv.trans halg
        have hineq2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.exp (α * u) ≤ 1 + β * u := fun u hu => by
          have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ α)
            (sub_nonneg.mpr hu.2) hu.1 (by ring : (1 - u) + u = 1)
          simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one] at hcvx
          calc Real.exp (α * u) ≤ (1 - u) * 1 + u * Real.exp α := by simpa [mul_comm] using hcvx
            _ ≤ (1 - u) * 1 + u * (1 + β) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_negη hu.1)
            _ = 1 + β * u := by ring
        have hexp2 : ∀ v ∈ Set.Icc (0 : ℝ) 1, (1 + β * v) * Real.exp (-β * v) ≤ 1 := fun v _ => by
          have hadd : 1 + β * v ≤ Real.exp (β * v) := by linarith [Real.add_one_le_exp (β * v)]
          calc (1 + β * v) * Real.exp (-β * v)
              ≤ Real.exp (β * v) * Real.exp (-β * v) := mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, show β * v + -β * v = 0 by ring, Real.exp_zero]
        let D : Ω → ℝ := fun ω => (1 - ε) * ∑ t ∈ Finset.range T, m t ω - ∑ t ∈ Finset.range T, x t ω
        let D' : Ω → ℝ := fun ω =>
          (1 - ε) * ∑ t ∈ Finset.range T, (μ[x t | ℱ t]) ω - ∑ t ∈ Finset.range T, x t ω
        have hD_sum_eq : ∀ ω, η * D ω = ∑ t ∈ Finset.range T, (α * x t ω - β * m t ω) := fun ω => by
          dsimp [D, α, β]
          rw [mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
        have hD_mgf : ∫ ω, Real.exp (η * D ω) ∂μ ≤ 1 := by
          simp_rw [hD_sum_eq]
          exact h_supermgf α β hineq2 hexp2 T
        have hD_int : Integrable (fun ω => Real.exp (η * D ω)) μ := by
          have hmeas : Measurable (fun ω => Real.exp (η * D ω)) :=
            Real.continuous_exp.measurable.comp
              ((((Finset.measurable_sum _ fun t _ => hm_meas0 t).const_mul (1 - ε)).sub
                (Finset.measurable_sum _ fun t _ => hx_meas0 t)).const_mul η)
          refine Integrable.of_bound hmeas.aestronglyMeasurable
            (Real.exp (η * ((1 - ε) * T + T))) (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hηpos.le)
          dsimp [D]
          have h1 : ∑ t ∈ Finset.range T, m t ω ≤ T := by
            calc ∑ t ∈ Finset.range T, m t ω ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ => (hm_range t ω).2
              _ = T := by simp
          have h2 : 0 ≤ ∑ t ∈ Finset.range T, x t ω :=
            Finset.sum_nonneg fun t _ => (hx_range t ω).1
          nlinarith
        have hDeq : D =ᵐ[μ] D' := by
          have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T, m t ω = (μ[x t | ℱ t]) ω :=
            (Filter.eventually_all_finset (Finset.range T)).mpr fun t _ => hm_ae t
          filter_upwards [hall] with ω hω
          dsimp [D, D']
          rw [Finset.sum_congr rfl hω]
        exact h_markov D D' hD_int hD_mgf hDeq
