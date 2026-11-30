-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.smooth_fit_right
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:26:03.581477+00:00
-- url     : https://prove2.me/submissions/9a74f0c2-5537-4793-8c3f-55b75858b00a

import Theorems.hex_94.hex_d7.Thm_PeskirShiryaev_AmericanPut_optimal_entry
import Theorems.hex_ff.hex_3f.Thm_PeskirShiryaev_AmericanPut_stopping_structure
import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
import Theorems.hex_8c.hex_f9.Thm_PeskirShiryaev_AmericanPut_exp_sampling
import Theorems.hex_9d.hex_0c.Thm_PeskirShiryaev_AmericanPut_lower_function

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology
open scoped NNReal ENNReal

namespace SmoothFitAux

lemma stock_eq {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    M.stock x s ω = x * M.stock 1 s ω := by
  simp [Model.stock]

lemma stock_pos {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {x : ℝ} (hx : 0 < x)
    (s : ℝ≥0) (ω : Ω) : 0 < M.stock x s ω := by
  unfold Model.stock; positivity

lemma stock_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (s : ℝ≥0) :
    Measurable (M.stock x s) := by
  unfold Model.stock
  have := (M.measurable s).measurable
  fun_prop

lemma tau_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ) (τ : Ω → ℝ≥0)
    (hτ : M.Admissible t τ) : Measurable τ := by
  refine measurable_of_Iic fun i => ?_
  have h := hτ.1 i
  have : τ ⁻¹' Set.Iic i = {ω | (τ ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]; exact WithTop.coe_le_coe.symm
  rw [this]; exact M.filtration.le i _ h

lemma stopped_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (τ : Ω → ℝ≥0)
    (hτ : Measurable τ) : Measurable (fun ω => M.stock x (τ ω) ω) := by
  have hB : StronglyMeasurable (Function.uncurry M.B) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable M.continuous M.measurable
  have h1 : Measurable (fun ω => M.B (τ ω) ω) :=
    hB.measurable.comp (hτ.prodMk measurable_id)
  have h2 : Measurable (fun ω => ((τ ω : ℝ≥0) : ℝ)) := measurable_coe_nnreal_real.comp hτ
  unfold Model.stock
  fun_prop

lemma optional_of_adm {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ) (τ : Ω → ℝ≥0)
    (hτ : M.Admissible t τ) :
    ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s} := by
  intro s
  have h := hτ.1.measurableSet_lt s
  have : {ω | τ ω < s} = {ω | (τ ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0)} := by
    ext ω; simp only [Set.mem_setOf_eq]; exact WithTop.coe_lt_coe.symm
  rw [this]; exact h

lemma reward_le_K {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {x : ℝ} (hx : 0 < x)
    (τ : Ω → ℝ≥0) : M.reward x τ ≤ M.K := by
  haveI := M.probability
  have hpt : ∀ ω, Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω) ≤ M.K := by
    intro ω
    have h1 : Real.exp (-M.r * τ ω) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := M.r_pos; have : (0:ℝ) ≤ τ ω := (τ ω).2; nlinarith
    have h2 : 0 ≤ M.payoff (M.stock x (τ ω) ω) := le_max_right _ _
    have h3 : M.payoff (M.stock x (τ ω) ω) ≤ M.K := by
      unfold Model.payoff
      have := stock_pos M hx (τ ω) ω
      have := M.K_pos
      exact max_le (by linarith) this.le
    have h0 : 0 ≤ Real.exp (-M.r * τ ω) := (Real.exp_pos _).le
    calc Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω) ≤ 1 * M.K := by
          exact mul_le_mul h1 h3 h2 zero_le_one
      _ = M.K := one_mul _
  unfold Model.reward
  by_cases hi : Integrable (fun ω => Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) M.P
  · calc _ ≤ ∫ _ω, M.K ∂M.P := integral_mono hi (integrable_const _) hpt
      _ = M.K := by simp
  · rw [integral_undef hi]; exact M.K_pos.le

end SmoothFitAux

open SmoothFitAux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ)
    (ht : t ∈ Set.Ico 0 M.T) (hb : 0 < M.boundary t) :
    Filter.Tendsto
      (fun ε => (M.value t (M.boundary t + ε) - M.value t (M.boundary t)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  classical
  haveI := M.probability
  obtain ⟨hVG, hVK, hVT, hVanti, hconv, hLip, hcont, hVpos⟩ := value_basic M
  obtain ⟨hmono, hbT, hbrange, hiff, hrc⟩ := stopping_structure M
  set b := M.boundary t with hbdef
  have hbK : b < M.K := (hbrange t ht).2
  have htT : t < M.T := ht.2
  have hVb : M.value t b = M.payoff b := (hiff t ht b hb).2 le_rfl
  have hGb : M.payoff b = M.K - b := by unfold Model.payoff; rw [max_eq_left]; linarith
  set h : ℝ≥0 := (M.T - t).toNNReal with hh
  have hhcoe : (h : ℝ) = M.T - t := Real.coe_toNNReal _ (by linarith)
  have hhpos : 0 < h := by rw [← NNReal.coe_pos, hhcoe]; linarith

  have hSh_int : Integrable (fun ω => M.stock 1 h ω) M.P := by
    have he := exp_sampling M 1 h (fun _ => h) (fun _ => le_rfl) (by
      intro s
      by_cases hs : h < s
      · simp [hs]
      · simp [hs])
    have hi := Integrable.of_integral_ne_zero (by rw [he]; norm_num)
    have := hi.const_mul (Real.exp (M.r * h))
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_assoc, ← Real.exp_add]; simp

  let F : ℝ → Set Ω := fun ε => {ω | ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < M.T - t →
      b ≤ (b + ε) * M.stock 1 (q : ℝ).toNNReal ω}
  have hFmeas : ∀ ε, MeasurableSet (F ε) := by
    intro ε
    have : F ε = ⋂ q : ℚ, ⋂ (_ : 0 ≤ (q : ℝ)), ⋂ (_ : (q : ℝ) < M.T - t),
        {ω | b ≤ (b + ε) * M.stock 1 (q : ℝ).toNNReal ω} := by
      ext ω; simp [F]
    rw [this]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const ((stock_meas M 1 _).const_mul _)
  have hFmono : ∀ ε ε', 0 < ε → ε ≤ ε' → F ε ⊆ F ε' := by
    intro ε ε' hε hεε' ω hω q hq0 hqT
    have h1 := hω q hq0 hqT
    have hS := (stock_pos M one_pos ((q : ℝ).toNNReal) ω).le
    nlinarith
  let g : ℝ → ℝ := fun ε => ∫ ω, (F ε).indicator (fun ω => M.stock 1 h ω) ω ∂M.P

  have hnull : M.P {ω | ∀ ε, 0 < ε → ω ∈ F ε} = 0 := by
    refine measure_mono_null ?_ (lower_function M (h / 2) (by positivity))
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢

    have hq1 : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < M.T - t →
        1 ≤ M.stock 1 (q : ℝ).toNNReal ω := by
      intro q hq0 hqT
      have hSpos := stock_pos M one_pos ((q : ℝ).toNNReal) ω
      set S := M.stock 1 (q : ℝ).toNNReal ω
      have hbS : b ≤ b * S := by
        refine le_of_forall_pos_le_add fun e he => ?_
        have := hω (e / S) (div_pos he hSpos) q hq0 hqT
        have : (b + e / S) * S = b * S + e := by field_simp
        linarith
      by_contra hlt
      push Not at hlt
      nlinarith
    intro u hu
    by_contra hlt
    push Not at hlt
    let f : ℝ → ℝ := fun v => M.stock 1 v.toNNReal ω
    have hfc : Continuous f := by
      have hc := M.continuous ω
      unfold f Model.stock
      have : Continuous (fun v : ℝ => M.B v.toNNReal ω) := hc.comp continuous_real_toNNReal
      fun_prop
    have hfu : f u = M.stock 1 u ω := by simp [f]
    have hev : ∀ᶠ w in 𝓝 (u : ℝ), f w < 1 :=
      hfc.continuousAt.eventually_lt continuousAt_const (by rw [hfu]; exact hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have huh : (u : ℝ) < M.T - t := by
      have : (u : ℝ) ≤ (h : ℝ) / 2 := by exact_mod_cast hu
      rw [hhcoe] at this; linarith
    obtain ⟨q, hq1', hq2'⟩ := exists_rat_btwn (lt_min (by linarith : (u : ℝ) < u + δ) huh)
    have hq0 : 0 ≤ (q : ℝ) := le_trans u.2 hq1'.le
    have hqT : (q : ℝ) < M.T - t := lt_of_lt_of_le hq2' (min_le_right _ _)
    have hdist : dist (q : ℝ) u < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith
      · have := lt_of_lt_of_le hq2' (min_le_left _ _); linarith
    have h1 := hball hdist
    have h2 := hq1 q hq0 hqT
    simp only [f] at h1
    linarith

  have glim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := M.P)
      (l := 𝓝[>] (0:ℝ)) (F := fun ε ω => (F ε).indicator (fun ω => M.stock 1 h ω) ω)
      (f := fun _ => (0:ℝ)) (fun ω => M.stock 1 h ω)
      (Eventually.of_forall fun ε => (hSh_int.indicator (hFmeas ε)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
          (fun ω _ => (stock_pos M one_pos h ω).le) ω)]
        exact Set.indicator_le_self' (fun ω _ => (stock_pos M one_pos h ω).le) ω)
      hSh_int ?_
    · simpa [g] using this
    · have hae : ∀ᵐ ω ∂M.P, ω ∉ {ω | ∀ ε, 0 < ε → ω ∈ F ε} := measure_eq_zero_iff_ae_notMem.1 hnull
      filter_upwards [hae] with ω hω
      simp only [not_forall] at hω
      obtain ⟨ε0, hε0, hnot⟩ := hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
      rw [Set.indicator_of_notMem]
      exact fun hmem => hnot (hFmono ε ε0 hε.1 hε.2.le hmem)

  have lower : ∀ ε, 0 < ε → ε ≤ M.K - b →
      -1 ≤ (M.value t (b + ε) - M.value t b) / ε := by
    intro ε hε hεK
    rw [le_div_iff₀ hε]
    have h1 := hVG t (b + ε) (by linarith)
    have h2 : M.payoff (b + ε) = M.K - b - ε := by
      unfold Model.payoff; rw [max_eq_left]; ring; linarith
    rw [hVb, hGb]; linarith

  have key : ∀ ε, 0 < ε → (M.value t (b + ε) - M.value t b) / ε ≤ -1 + g ε := by
    intro ε hε
    obtain ⟨τ, hτadm, hrew, hpath⟩ := optimal_entry M t (b + ε) ⟨ht.1, ht.2.le⟩ (by linarith)
    have hτm := tau_meas M t τ hτadm
    have hopt := optional_of_adm M t τ hτadm
    have hbdd : BddAbove {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward b τ} := by
      refine ⟨M.K, ?_⟩
      rintro v ⟨σ, -, rfl⟩
      exact reward_le_K M hb σ
    have hVbτ : M.reward b τ ≤ M.value t b := le_csSup hbdd ⟨τ, hτadm, rfl⟩

    set E : Ω → ℝ := fun ω => M.stock 1 (τ ω) ω with hE
    have hEm : Measurable E := stopped_meas M 1 τ hτm
    have hEpos : ∀ ω, 0 < E ω := fun ω => stock_pos M one_pos (τ ω) ω
    have hdm : Measurable (fun ω => Real.exp (-M.r * τ ω)) := by
      have : Measurable (fun ω => ((τ ω : ℝ≥0) : ℝ)) := measurable_coe_nnreal_real.comp hτm
      fun_prop
    have hexp := exp_sampling M 1 h τ hτadm.2 hopt
    have hDE_int : Integrable (fun ω => Real.exp (-M.r * τ ω) * E ω) M.P :=
      Integrable.of_integral_ne_zero (by simp only [hE]; rw [hexp]; norm_num)
    have hpay_int : ∀ x : ℝ, 0 < x →
        Integrable (fun ω => Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) M.P := by
      intro x hx
      refine Integrable.of_bound (C := M.K) ?_ (Eventually.of_forall fun ω => ?_)
      · have := stopped_meas M x τ hτm
        unfold Model.payoff
        exact (by fun_prop : Measurable _).aestronglyMeasurable
      · have h1 : Real.exp (-M.r * τ ω) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := M.r_pos; have : (0:ℝ) ≤ τ ω := (τ ω).2; nlinarith
        have h2 : 0 ≤ M.payoff (M.stock x (τ ω) ω) := le_max_right _ _
        have h3 : M.payoff (M.stock x (τ ω) ω) ≤ M.K := by
          unfold Model.payoff
          have := stock_pos M hx (τ ω) ω
          exact max_le (by linarith) M.K_pos.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h2)]
        calc _ ≤ 1 * M.K := mul_le_mul h1 h3 h2 zero_le_one
          _ = M.K := one_mul _
    have hInd_int : Integrable ((F ε).indicator (fun ω => M.stock 1 h ω)) M.P :=
      hSh_int.indicator (hFmeas ε)

    have hpt : ∀ ω, Real.exp (-M.r * τ ω) * M.payoff (M.stock (b + ε) (τ ω) ω) -
        Real.exp (-M.r * τ ω) * M.payoff (M.stock b (τ ω) ω) ≤
        -ε * (Real.exp (-M.r * τ ω) * E ω) +
          ε * (F ε).indicator (fun ω => M.stock 1 h ω) ω := by
      intro ω
      have hXe : M.stock (b + ε) (τ ω) ω = (b + ε) * E ω := stock_eq M _ _ _
      have hXb : M.stock b (τ ω) ω = b * E ω := stock_eq M _ _ _
      rw [hXe, hXb]
      have hd0 : 0 < Real.exp (-M.r * τ ω) := Real.exp_pos _
      have hind0 : 0 ≤ (F ε).indicator (fun ω => M.stock 1 h ω) ω :=
        Set.indicator_nonneg (fun ω _ => (stock_pos M one_pos h ω).le) ω
      have hEp := hEpos ω
      by_cases hlt : (b + ε) * E ω < M.K
      · have e1 : M.payoff ((b + ε) * E ω) = M.K - (b + ε) * E ω := by
          unfold Model.payoff; rw [max_eq_left]; linarith
        have e2 : M.payoff (b * E ω) = M.K - b * E ω := by
          unfold Model.payoff; rw [max_eq_left]; nlinarith
        rw [e1, e2]
        nlinarith
      · push Not at hlt

        have hτh : τ ω = h := by
          rcases lt_or_eq_of_le (hτadm.2 ω) with hlt' | heq
          · exfalso
            have hτT : ((τ ω : ℝ≥0) : ℝ) < M.T - t := by
              rw [← hhcoe]; exact_mod_cast hlt'
            have hmem : t + τ ω ∈ Set.Ico 0 M.T :=
              ⟨by have := (τ ω).2; linarith [ht.1], by linarith⟩
            have hV := (hpath ω).1
            have hpos := stock_pos M (by linarith : (0:ℝ) < b + ε) (τ ω) ω
            have hle := (hiff (t + τ ω) hmem _ hpos).1 hV
            have := (hbrange (t + τ ω) hmem).2
            rw [hXe] at hle
            linarith
          · exact heq
        have hmemF : ω ∈ F ε := by
          intro q hq0 hqT
          set u : ℝ≥0 := (q : ℝ).toNNReal with hu
          have hucoe : (u : ℝ) = q := Real.coe_toNNReal _ hq0
          have hut : u < τ ω := by
            rw [hτh, ← NNReal.coe_lt_coe, hucoe, hhcoe]; exact hqT
          have hlt2 := (hpath ω).2 u hut
          have hmem : t + u ∈ Set.Ico 0 M.T :=
            ⟨by rw [hucoe]; linarith [ht.1], by rw [hucoe]; linarith⟩
          have hpos := stock_pos M (by linarith : (0:ℝ) < b + ε) u ω
          have hne : M.value (t + u) (M.stock (b + ε) u ω) ≠ M.payoff (M.stock (b + ε) u ω) :=
            ne_of_gt hlt2
          have hgt : M.boundary (t + u) < M.stock (b + ε) u ω := by
            by_contra hc; push Not at hc
            exact hne ((hiff (t + u) hmem _ hpos).2 hc)
          have hbm : b ≤ M.boundary (t + u) := hmono (by have := u.2; linarith)
          rw [stock_eq M (b + ε) u ω] at hgt
          linarith
        have hind : (F ε).indicator (fun ω => M.stock 1 h ω) ω = M.stock 1 h ω :=
          Set.indicator_of_mem hmemF _
        have e1 : M.payoff ((b + ε) * E ω) = 0 := by
          unfold Model.payoff; rw [max_eq_right]; linarith
        have e2 : 0 ≤ M.payoff (b * E ω) := le_max_right _ _
        rw [e1, hind]
        have hEh : E ω = M.stock 1 h ω := by simp only [hE, hτh]
        have hd1 : Real.exp (-M.r * τ ω) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := M.r_pos; have : (0:ℝ) ≤ τ ω := (τ ω).2; nlinarith
        rw [← hEh]
        have : Real.exp (-M.r * τ ω) * E ω ≤ E ω := by nlinarith
        nlinarith

    have hint1 := hpay_int (b + ε) (by linarith)
    have hint2 := hpay_int b hb
    have hdiff : M.value t (b + ε) - M.value t b ≤ -ε + ε * g ε := by
      have h1 : M.value t (b + ε) - M.value t b ≤ M.reward (b + ε) τ - M.reward b τ := by
        rw [hrew]; linarith
      have h2 : M.reward (b + ε) τ - M.reward b τ =
          ∫ ω, (Real.exp (-M.r * τ ω) * M.payoff (M.stock (b + ε) (τ ω) ω) -
            Real.exp (-M.r * τ ω) * M.payoff (M.stock b (τ ω) ω)) ∂M.P := by
        unfold Model.reward; rw [integral_sub hint1 hint2]
      have h3 : ∫ ω, (Real.exp (-M.r * τ ω) * M.payoff (M.stock (b + ε) (τ ω) ω) -
            Real.exp (-M.r * τ ω) * M.payoff (M.stock b (τ ω) ω)) ∂M.P ≤
          ∫ ω, (-ε * (Real.exp (-M.r * τ ω) * E ω) +
            ε * (F ε).indicator (fun ω => M.stock 1 h ω) ω) ∂M.P :=
        integral_mono (hint1.sub hint2) ((hDE_int.const_mul _).add (hInd_int.const_mul _)) hpt
      have h4 : ∫ ω, (-ε * (Real.exp (-M.r * τ ω) * E ω) +
            ε * (F ε).indicator (fun ω => M.stock 1 h ω) ω) ∂M.P = -ε + ε * g ε := by
        rw [integral_add (hDE_int.const_mul _) (hInd_int.const_mul _), integral_const_mul,
          integral_const_mul]
        simp only [hE]; rw [hexp]; simp only [g]; ring
      linarith
    rw [div_le_iff₀ hε]
    nlinarith

  have hup : Tendsto (fun ε => -1 + g ε) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1:ℝ))).add glim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · have hmem : Set.Ioo 0 (M.K - b) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with ε hε using lower ε hε.1 hε.2.le
  · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε
