-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.candidate_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:08:16.499623+00:00
-- url     : https://prove2.me/submissions/da01380f-fe0b-41d1-9d61-e69d1676781d

import Theorems.hex_ec.hex_c2.Thm_PeskirShiryaev_AmericanPut_early_exercise_premium
import Theorems.hex_ff.hex_3f.Thm_PeskirShiryaev_AmericanPut_stopping_structure
import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
import Theorems.hex_56.hex_f9.Thm_PeskirShiryaev_AmericanPut_U_sampling
import Theorems.hex_8c.hex_f9.Thm_PeskirShiryaev_AmericanPut_exp_sampling

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

lemma candB_integral_exp (r a b : ℝ) (hr : 0 < r) :
    ∫ u in a..b, Real.exp (-r * u) = (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
  have hd : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun u => -Real.exp (-r * u) / r) (Real.exp (-r * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => -r * u) (-r) u := by
      simpa using (hasDerivAt_id u).const_mul (-r)
    have h2 := (h1.exp).neg.div_const r
    have e : -(Real.exp (-r * u) * -r) / r = Real.exp (-r * u) := by
      field_simp
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma candB_expmom {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ) (hs : 0 < s) (h : ℝ≥0) :
    Integrable (fun ω => Real.exp (s * M.B h ω)) M.P ∧
    ∫ ω, Real.exp (s * M.B h ω) ∂M.P = Real.exp (s ^ 2 * h / 2) := by
  let M' : Model Ω := { M with sigma := s, sigma_pos := hs }
  have key : ∫ ω, Real.exp (-M.r * (h:ℝ)) * (1 * Real.exp (s * M.B h ω + (M.r - s ^ 2 / 2) * (h:ℝ))) ∂M.P = 1 :=
    exp_sampling M' 1 h (fun _ => h) (fun _ => le_rfl) (fun u => MeasurableSet.const _)
  have hpt : (fun ω => Real.exp (-M.r * (h:ℝ)) * (1 * Real.exp (s * M.B h ω + (M.r - s ^ 2 / 2) * (h:ℝ))))
      = fun ω => Real.exp (-(s ^ 2 * h / 2)) * Real.exp (s * M.B h ω) := by
    funext ω; rw [one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hpt] at key
  have hint0 : Integrable (fun ω => Real.exp (-(s ^ 2 * h / 2)) * Real.exp (s * M.B h ω)) M.P :=
    Integrable.of_integral_ne_zero (by rw [key]; norm_num)
  have hint : Integrable (fun ω => Real.exp (s * M.B h ω)) M.P := by
    have := hint0.const_mul (Real.exp (s ^ 2 * h / 2))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_assoc, ← Real.exp_add]; simp
  refine ⟨hint, ?_⟩
  rw [integral_const_mul] at key
  calc ∫ ω, Real.exp (s * M.B h ω) ∂M.P
      = Real.exp (s ^ 2 * h / 2) * (Real.exp (-(s ^ 2 * h / 2)) * ∫ ω, Real.exp (s * M.B h ω) ∂M.P) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (s ^ 2 * h / 2) := by rw [key, mul_one]

lemma candB_stock_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (s : ℝ≥0) :
    Measurable (M.stock x s) := by
  have := (M.measurable s).measurable
  unfold Model.stock; fun_prop

lemma candB_stock_cont {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (ω : Ω) :
    Continuous (fun u : ℝ => M.stock x u.toNNReal ω) := by
  have h1 : Continuous fun u : ℝ => M.B u.toNNReal ω := (M.continuous ω).comp continuous_real_toNNReal
  have h2 : Continuous fun u : ℝ => ((u.toNNReal : ℝ≥0) : ℝ) := NNReal.continuous_coe.comp continuous_real_toNNReal
  unfold Model.stock; fun_prop

lemma candB_stock_pos {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (hx : 0 < x) (s : ℝ≥0) (ω : Ω) :
    0 < M.stock x s ω := by
  unfold Model.stock; positivity

def candB_A {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x m h : ℝ) : Set Ω :=
  ⋃ (q : ℚ) (_ : 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ h), {ω | M.stock x (q:ℝ).toNNReal ω < m}

lemma candB_A_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x m h : ℝ) :
    MeasurableSet (candB_A M x m h) := by
  unfold candB_A
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt (candB_stock_meas M x _) measurable_const

lemma candB_nocross {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x m h : ℝ) (hh : 0 < h) (ω : Ω)
    (hω : ω ∉ candB_A M x m h) (u : ℝ) (hu : u ∈ Set.Icc 0 h) : m ≤ M.stock x u.toNNReal ω := by
  by_contra hlt
  push Not at hlt
  have hO : IsOpen {v : ℝ | M.stock x v.toNNReal ω < m} :=
    isOpen_lt (candB_stock_cont M x ω) continuous_const
  have hcl : u ∈ closure (Set.Ioo 0 h) := by rw [closure_Ioo hh.ne]; exact hu
  obtain ⟨v, hv1, hv2⟩ := (mem_closure_iff.1 hcl) _ hO hlt
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hO.inter isOpen_Ioo) ⟨v, hv1, hv2⟩
  apply hω
  unfold candB_A
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨q, ⟨hq.2.1.le, hq.2.2.le⟩, hq.1⟩

lemma candB_A_tendsto {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x m : ℝ) (hmx : m < x) :
    Filter.Tendsto (fun n : ℕ => M.P (candB_A M x m (1 / ((n:ℝ) + 1)))) Filter.atTop (nhds 0) := by
  have := M.probability
  have hanti : Antitone (fun n : ℕ => candB_A M x m (1 / ((n:ℝ) + 1))) := by
    intro n n' hnn' ω hω
    simp only [candB_A, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨q, ⟨hq0, hqh⟩, hlt⟩ := hω
    refine ⟨q, ⟨hq0, hqh.trans ?_⟩, hlt⟩
    apply one_div_le_one_div_of_le (by positivity)
    have : (n:ℝ) ≤ n' := by exact_mod_cast hnn'
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := M.P)
    (fun n : ℕ => (candB_A_meas M x m (1 / ((n:ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hnull : M.P (⋂ n : ℕ, candB_A M x m (1 / ((n:ℝ) + 1))) = 0 := by
    have hB0 := M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
    refine measure_mono_null ?_ (ae_iff.1 hB0)
    intro ω hω
    simp only [Set.mem_ofPred_eq]
    intro h0
    have hf0 : M.stock x (0:ℝ).toNNReal ω = x := by
      unfold Model.stock; simp [h0]
    have hev : ∀ᶠ u in nhds (0:ℝ), m < M.stock x u.toNNReal ω :=
      ((candB_stock_cont M x ω).tendsto 0).eventually (lt_mem_nhds (by rw [hf0]; exact hmx))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hωn := Set.mem_iInter.1 hω n
    simp only [candB_A, Set.mem_iUnion, Set.mem_ofPred_eq] at hωn
    obtain ⟨q, ⟨hq0, hqh⟩, hlt⟩ := hωn
    have : m < M.stock x (q:ℝ).toNNReal ω := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hq0]; linarith)
    linarith
  rw [hnull] at ht
  exact ht

lemma candB_sampling {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t a x m D p : ℝ) (h : ℝ≥0)
    (hh : 0 < (h:ℝ)) (hht : (h:ℝ) ≤ t) (htT : t ≤ M.T) (hx : 0 < x) (hxK : x < M.K)
    (hsa : ∀ s < t, M.boundary s ≤ a) (ham : a < m) (hp : 0 < p)
    (hbound : ∀ ω, M.value t (M.stock x h ω) ≤
      M.K - M.stock x h ω + D * Real.exp (p * M.sigma * M.B h ω)) :
    M.K - x ≤ Real.exp (-M.r * h) * M.K - x +
      Real.exp (-M.r * h) * D * Real.exp ((p * M.sigma) ^ 2 * h / 2) +
      M.r * M.K * h * (M.P (candB_A M x m h)).toReal := by
  obtain ⟨hmono, -, -, -, -⟩ := stopping_structure M
  obtain ⟨hVG, -, -, -, -, -, -, -⟩ := value_basic M
  have := M.probability
  have ht' : t - h ∈ Set.Icc 0 M.T := ⟨by linarith, by linarith⟩
  have ht : t ∈ Set.Icc 0 M.T := ⟨by linarith, htT⟩
  have hUS := U_sampling M M.boundary hmono.measurable hmono.countable_not_continuousAt (t - h) x ht' hx
    (fun _ => h) (fun _ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (by linarith))
    (fun s => MeasurableSet.const _)
  simp only [sub_add_cancel] at hUS
  have hVt' : M.value (t - h) x = M.U M.boundary (t - h) x := early_exercise_premium M _ x ht' hx
  have hUV : ∀ y, 0 < y → M.U M.boundary t y = M.value t y :=
    fun y hy => (early_exercise_premium M t y ht hy).symm
  have hG : M.K - x ≤ M.value (t - h) x := by
    refine le_trans ?_ (hVG _ _ hx)
    unfold Model.payoff; exact le_max_left _ _
  rw [← hVt'] at hUS
  have hpos : 0 < M.value (t - h) x := by linarith
  rw [hUS] at hpos
  have hFint := Integrable.of_integral_ne_zero hpos.ne'
  have hE := exp_sampling M x h (fun _ => h) (fun _ => le_rfl) (fun s => MeasurableSet.const _)
  have i1 : Integrable (fun _ : Ω => Real.exp (-M.r * h) * M.K) M.P := integrable_const _
  have i2 : Integrable (fun ω => Real.exp (-M.r * h) * M.stock x h ω) M.P :=
    Integrable.of_integral_ne_zero (by rw [hE]; exact hx.ne')
  have hmom := candB_expmom M (p * M.sigma) (mul_pos hp M.sigma_pos) h
  have i3 : Integrable (fun ω => Real.exp (-M.r * h) * D * Real.exp (p * M.sigma * M.B h ω)) M.P :=
    hmom.1.const_mul _
  have i4 : Integrable (fun ω => M.r * M.K * h * (candB_A M x m h).indicator 1 ω) M.P :=
    ((integrable_const (1:ℝ)).indicator (candB_A_meas M x m h)).const_mul _
  have i123 : Integrable (fun ω => Real.exp (-M.r * h) * M.K - Real.exp (-M.r * h) * M.stock x h ω +
      Real.exp (-M.r * h) * D * Real.exp (p * M.sigma * M.B h ω)) M.P := (i1.sub i2).add i3
  have i12 : Integrable (fun ω => Real.exp (-M.r * h) * M.K - Real.exp (-M.r * h) * M.stock x h ω) M.P :=
    i1.sub i2
  have hgint : Integrable (fun ω => Real.exp (-M.r * h) * M.K - Real.exp (-M.r * h) * M.stock x h ω +
      Real.exp (-M.r * h) * D * Real.exp (p * M.sigma * M.B h ω) +
      M.r * M.K * h * (candB_A M x m h).indicator 1 ω) M.P := i123.add i4
  have hg : ∫ ω, (Real.exp (-M.r * h) * M.K - Real.exp (-M.r * h) * M.stock x h ω +
      Real.exp (-M.r * h) * D * Real.exp (p * M.sigma * M.B h ω) +
      M.r * M.K * h * (candB_A M x m h).indicator 1 ω) ∂M.P =
      Real.exp (-M.r * h) * M.K - x +
      Real.exp (-M.r * h) * D * Real.exp ((p * M.sigma) ^ 2 * h / 2) +
      M.r * M.K * h * (M.P (candB_A M x m h)).toReal := by
    rw [integral_add i123 i4, integral_add i12 i3, integral_sub i1 i2,
      integral_const, hE, integral_const_mul, hmom.2, integral_const_mul,
      integral_indicator_one (candB_A_meas M x m h)]
    simp [measureReal_def]
  rw [← hg]
  refine hG.trans (le_of_eq_of_le hUS ?_)
  refine integral_mono hFint hgint (fun ω => ?_)
  have hy := candB_stock_pos M x hx h ω
  have h1 : M.U M.boundary t (M.stock x h ω) ≤
      M.K - M.stock x h ω + D * Real.exp (p * M.sigma * M.B h ω) := by
    rw [hUV _ hy]; exact hbound ω
  have h2 : ∫ u in (0:ℝ)..(h:ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t - h + v)} (fun _ => (1 : ℝ)) u
      ≤ h * (candB_A M x m h).indicator 1 ω := by
    by_cases hω : ω ∈ candB_A M x m h
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (h:ℝ)) (C := 1)
        (f := fun u => Real.exp (-M.r * u) *
          Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t - h + v)} (fun _ => (1 : ℝ)) u)
        (by
          intro u hu
          rw [Set.uIoc_of_le hh.le] at hu
          have he : Real.exp (-M.r * u) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [M.r_pos, hu.1]
          rw [Real.norm_eq_abs, abs_le]
          by_cases hs : u ∈ {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t - h + v)}
          · rw [Set.indicator_of_mem hs]
            constructor <;> nlinarith [Real.exp_pos (-M.r * u)]
          · rw [Set.indicator_of_notMem hs]; constructor <;> simp)
      rw [sub_zero, abs_of_pos hh, one_mul] at hn
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hn)
    · rw [Set.indicator_of_notMem hω, mul_zero]
      apply le_of_eq
      rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      have hm := candB_nocross M x m h hh ω hω u ⟨hu.1.le, hu.2.le⟩
      have hb := hsa (t - h + u) (by linarith [hu.2])
      rw [Set.indicator_of_notMem, mul_zero]
      simp only [Set.mem_ofPred_eq, not_le]
      linarith
  have e : Real.exp (-M.r * h) * M.K - Real.exp (-M.r * h) * M.stock x h ω +
      Real.exp (-M.r * h) * D * Real.exp (p * M.sigma * M.B h ω) +
      M.r * M.K * h * (candB_A M x m h).indicator 1 ω =
      Real.exp (-M.r * h) * (M.K - M.stock x h ω + D * Real.exp (p * M.sigma * M.B h ω)) +
      M.r * M.K * (h * (candB_A M x m h).indicator 1 ω) := by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left h2 (mul_pos M.r_pos M.K_pos).le)

lemma candB_num1 (r hr' : ℝ) (hr : 0 < r) (hr0 : 0 < hr') (h3 : r * hr' ≤ 1 / 2) :
    r * hr' / 2 ≤ 1 - Real.exp (-r * hr') := by
  have h1 := Real.add_one_le_exp (r * hr')
  have h2 : Real.exp (-r * hr') * Real.exp (r * hr') = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-r * hr')
  have hy0 : 0 ≤ r * hr' := (mul_pos hr hr0).le
  have h5 : Real.exp (-r * hr') * (r * hr' + 1) ≤ 1 := by
    calc Real.exp (-r * hr') * (r * hr' + 1) ≤ Real.exp (-r * hr') * Real.exp (r * hr') :=
          mul_le_mul_of_nonneg_left h1 h4.le
      _ = 1 := h2
  have h6 : 1 ≤ (1 - r * hr' / 2) * (r * hr' + 1) := by nlinarith
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right (show Real.exp (-r * hr') > 1 - r * hr' / 2 by linarith)
    (by positivity : (0:ℝ) < r * hr' + 1)
  linarith

lemma candB_num2 (A hr' : ℝ) (hA : 0 < A) (hr0 : 0 < hr') :
    Real.exp (-(A / hr')) ≤ 2 * hr' ^ 2 / A ^ 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := A / hr') (by positivity)
  have hpos : 0 < (A / hr') ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (A / hr'))⁻¹ ≤ ((A / hr') ^ 2 / 2)⁻¹ :=
        inv_anti₀ hpos (by linarith [div_pos hA hr0])
    _ = 2 * hr' ^ 2 / A ^ 2 := by field_simp

lemma candB_hbound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t c x L γ p hr' D : ℝ) (h : ℝ≥0)
    (hh : (h:ℝ) = hr') (hγ : γ = M.r - M.sigma ^ 2 / 2) (hxL : x = c * Real.exp (-L))
    (hc0 : 0 < c) (hx0 : 0 < x) (hp1 : 1 ≤ p) (hD_def : D = c * Real.exp (p * (γ * hr' - L)))
    (hVeq : ∀ y, 0 < y → y ≤ c → M.value t y = M.K - y)
    (hVK : ∀ y, 0 < y → M.value t y ≤ M.K) :
    ∀ ω, M.value t (M.stock x h ω) ≤
      M.K - M.stock x h ω + D * Real.exp (p * M.sigma * M.B h ω) := by
  intro ω
  obtain ⟨Z, hZ_def⟩ : ∃ Z, Z = M.sigma * M.B h ω + γ * hr' - L := ⟨_, rfl⟩
  have hy : M.stock x h ω = c * Real.exp Z := by
    unfold Model.stock
    rw [hxL, mul_assoc, ← Real.exp_add, hZ_def, hγ, hh]
    congr 2; ring
  have hD : D * Real.exp (p * M.sigma * M.B h ω) = c * Real.exp (p * Z) := by
    rw [hD_def, mul_assoc, ← Real.exp_add, hZ_def]; congr 2; ring
  have hypos := candB_stock_pos M x hx0 h ω
  rw [hD]
  by_cases hyc : M.stock x h ω ≤ c
  · rw [hVeq _ hypos hyc]
    have : 0 ≤ c * Real.exp (p * Z) := by positivity
    linarith
  · push Not at hyc
    have hZ : 0 < Z := by
      by_contra hZ
      push Not at hZ
      have : Real.exp Z ≤ 1 := Real.exp_le_one_iff.2 hZ
      rw [hy] at hyc
      have := mul_le_mul_of_nonneg_left this hc0.le
      linarith
    have hez : Real.exp Z ≤ Real.exp (p * Z) := Real.exp_le_exp.2 (le_mul_of_one_le_left hZ.le hp1)
    have hV := hVK _ hypos
    have : M.stock x h ω ≤ c * Real.exp (p * Z) := by
      rw [hy]; exact mul_le_mul_of_nonneg_left hez hc0.le
    linarith

lemma candB_left {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ) (ht0 : 0 < t) (htT : t ≤ M.T) :
    sSup (M.boundary '' Set.Iio t) = M.boundary t := by
  obtain ⟨hmono, hbT, hb01, hstop, -⟩ := stopping_structure M
  obtain ⟨-, hVK, hVT, -, -, -, -, -⟩ := value_basic M
  have hbdd : BddAbove (M.boundary '' Set.Iio t) :=
    ⟨M.boundary t, by rintro _ ⟨s, hs, rfl⟩; exact hmono (le_of_lt hs)⟩
  have hne : (M.boundary '' Set.Iio t).Nonempty := ⟨_, 0, ht0, rfl⟩
  have hale : sSup (M.boundary '' Set.Iio t) ≤ M.boundary t :=
    csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact hmono (le_of_lt hs))
  obtain ⟨a, ha_def⟩ : ∃ a, a = sSup (M.boundary '' Set.Iio t) := ⟨_, rfl⟩
  rw [← ha_def] at hale ⊢
  have hsa : ∀ s < t, M.boundary s ≤ a := fun s hs => ha_def ▸ le_csSup hbdd ⟨s, hs, rfl⟩
  have ha0 : 0 ≤ a := le_trans (hb01 0 ⟨le_rfl, M.T_pos⟩).1 (hsa 0 ht0)
  by_contra hne'
  have hlt : a < M.boundary t := lt_of_le_of_ne hale hne'
  obtain ⟨c, hc_def⟩ : ∃ c, c = M.boundary t := ⟨_, rfl⟩
  rw [← hc_def] at hlt
  have hcK : c ≤ M.K := by
    rcases eq_or_lt_of_le htT with h | h
    · rw [hc_def, h, hbT]
    · rw [hc_def]; exact (hb01 t ⟨ht0.le, h⟩).2.le
  have hVeq : ∀ y, 0 < y → y ≤ c → M.value t y = M.K - y := by
    intro y hy hyc
    have : M.value t y = M.payoff y := by
      rcases eq_or_lt_of_le htT with h | h
      · exact hVT t y h.ge hy
      · exact (hstop t ⟨ht0.le, h⟩ y hy).2 (hc_def ▸ hyc)
    rw [this]; unfold Model.payoff; rw [max_eq_left (by linarith)]
  obtain ⟨x, hx_def⟩ : ∃ x, x = (a + c) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = (a + x) / 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by linarith
  have hxc : x < c := by linarith
  have hc0 : 0 < c := by linarith
  have ham : a < m := by linarith
  have hmx : m < x := by linarith
  have hxK : x < M.K := by linarith
  have hσ := M.sigma_pos
  have hr := M.r_pos
  have hK := M.K_pos
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = M.r - M.sigma ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L, L = Real.log (c / x) := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hL_def]; exact Real.log_pos ((one_lt_div hx0).2 hxc)
  have hxL : x = c * Real.exp (-L) := by
    rw [Real.exp_neg, hL_def, Real.exp_log (div_pos hc0 hx0)]; field_simp
  obtain ⟨k, hk_def⟩ : ∃ k, k = L / M.sigma ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A, A = L ^ 2 / (2 * M.sigma ^ 2) := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C, C = c * Real.exp (k * γ) := ⟨_, rfl⟩
  have hk : 0 < k := by rw [hk_def]; positivity
  have hA : 0 < A := by rw [hA_def]; positivity
  have hC : 0 < C := by rw [hC_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = min (min t k) (min (1 / (2 * M.r)) (M.r * M.K * A ^ 2 / (8 * C))) :=
    ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδ_def]
    exact lt_min (lt_min ht0 hk) (lt_min (by positivity) (by positivity))
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n:ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      M.P (candB_A M x m (1 / ((n:ℝ) + 1))) < ENNReal.ofReal (1 / 4) :=
    (candB_A_tendsto M x m hmx).eventually (gt_mem_nhds (by simp))
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  obtain ⟨hr', hr'_def⟩ : ∃ hr', hr' = 1 / ((n:ℝ) + 1) := ⟨_, rfl⟩
  rw [← hr'_def] at hn1 hn2
  have hr0 : 0 < hr' := by rw [hr'_def]; positivity
  have hPn : (M.P (candB_A M x m hr')).toReal < 1 / 4 := ENNReal.toReal_lt_of_lt_ofReal hn2
  have hδ1 : δ ≤ t := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ k := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 / (2 * M.r) := by rw [hδ_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ M.r * M.K * A ^ 2 / (8 * C) := by
    rw [hδ_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  let h : ℝ≥0 := ⟨hr', hr0.le⟩
  have hh : (h:ℝ) = hr' := rfl
  obtain ⟨p, hp_def⟩ : ∃ p, p = k / hr' := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hp_def, le_div_iff₀ hr0]; linarith
  obtain ⟨D, hD_def⟩ : ∃ D, D = c * Real.exp (p * (γ * hr' - L)) := ⟨_, rfl⟩
  have hbound := candB_hbound M t c x L γ p hr' D h hh hγ hxL hc0 hx0 hp1 hD_def
    (fun y hy hyc => hVeq y hy hyc) (fun y hy => hVK t y hy)
  have key := candB_sampling M t a x m D p h (by rw [hh]; exact hr0) (by rw [hh]; linarith) htT hx0 hxK
    hsa ham (by linarith) hbound
  rw [hh] at key
  have hexpo : D * Real.exp ((p * M.sigma) ^ 2 * hr' / 2) = C * Real.exp (-(A / hr')) := by
    rw [hD_def, hC_def, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hp_def, hA_def, hk_def]
    field_simp
    ring
  have hexpA : Real.exp (-(A / hr')) ≤ 2 * hr' ^ 2 / A ^ 2 := candB_num2 A hr' hA hr0
  have hexpr : M.r * hr' / 2 ≤ 1 - Real.exp (-M.r * hr') := candB_num1 M.r hr' hr hr0 (by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * M.r)).1 (le_trans hn1.le hδ3)
      linarith)
  have hel : Real.exp (-M.r * hr') ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hr hr0; linarith)
  have hDE : 0 ≤ C * Real.exp (-(A / hr')) := by positivity
  rw [mul_assoc (Real.exp (-M.r * hr')) D, hexpo] at key
  have hCbound : C * (2 * hr' ^ 2 / A ^ 2) < M.r * M.K * hr' / 4 := by
    have h8 := (lt_div_iff₀ (by positivity : (0:ℝ) < 8 * C)).1 (lt_of_lt_of_le hn1 hδ4)
    rw [show C * (2 * hr' ^ 2 / A ^ 2) = hr' * (2 * C * hr') / A ^ 2 by ring,
      div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left h8 (by positivity : (0:ℝ) < hr' / 4)
    linarith
  have hPb : M.r * M.K * hr' * (M.P (candB_A M x m hr')).toReal ≤ M.r * M.K * hr' / 4 := by
    have := mul_le_mul_of_nonneg_left hPn.le (by positivity : (0:ℝ) ≤ M.r * M.K * hr')
    linarith
  have hT1 : Real.exp (-M.r * hr') * (C * Real.exp (-(A / hr'))) ≤ C * (2 * hr' ^ 2 / A ^ 2) := by
    calc Real.exp (-M.r * hr') * (C * Real.exp (-(A / hr'))) ≤ 1 * (C * Real.exp (-(A / hr'))) :=
          mul_le_mul_of_nonneg_right hel hDE
      _ ≤ C * (2 * hr' ^ 2 / A ^ 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hexpA hC.le
  have hKr : M.K * (M.r * hr' / 2) ≤ M.K * (1 - Real.exp (-M.r * hr')) :=
    mul_le_mul_of_nonneg_left hexpr hK.le
  linarith

lemma candB_pos {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ) (ht : t ∈ Set.Ioo 0 M.T) :
    0 < M.boundary t := by
  obtain ⟨hmono, -, -, -, -⟩ := stopping_structure M
  obtain ⟨hVG, -, -, -, -, -, -, -⟩ := value_basic M
  have := M.probability
  by_contra hle
  push Not at hle
  have hbu : ∀ u ≤ t, M.boundary u ≤ 0 := fun u hu => (hmono hu).trans hle
  have hr := M.r_pos
  have hK := M.K_pos
  have hT := M.T_pos
  have het : Real.exp (-M.r * t) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [ht.1]
  have h1e : 0 < 1 - Real.exp (-M.r * t) := by linarith
  obtain ⟨x, hx_def⟩ : ∃ x, x = M.K * (1 - Real.exp (-M.r * t)) / 2 := ⟨_, rfl⟩
  have hx : 0 < x := by rw [hx_def]; positivity
  have hV : M.K - x ≤ M.value 0 x := by
    refine le_trans ?_ (hVG 0 x hx)
    unfold Model.payoff; exact le_max_left _ _
  have hP := early_exercise_premium M 0 x ⟨le_rfl, hT.le⟩ hx
  simp only [sub_zero, zero_add] at hP
  have term1 : ∫ ω, M.payoff (M.stock x M.T.toNNReal ω) ∂M.P ≤ M.K := by
    calc ∫ ω, M.payoff (M.stock x M.T.toNNReal ω) ∂M.P ≤ ∫ _ω, M.K ∂M.P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _) (integrable_const _)
            (ae_of_all _ fun ω => max_le (by linarith [candB_stock_pos M x hx M.T.toNNReal ω]) hK.le)
      _ = M.K := by simp
  have term2 : ∫ u in (0:ℝ)..M.T, Real.exp (-M.r * u) *
      (M.P {ω | M.stock x u.toNNReal ω ≤ M.boundary u}).toReal ≤
      (Real.exp (-M.r * t) - Real.exp (-M.r * M.T)) / M.r := by
    rw [intervalIntegral.integral_of_le hT.le]
    have gint : Integrable ((Set.Ioi t).indicator (fun u => Real.exp (-M.r * u)))
        (volume.restrict (Set.Ioc 0 M.T)) :=
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self).indicator
        measurableSet_Ioi
    calc ∫ u in Set.Ioc 0 M.T, Real.exp (-M.r * u) *
          (M.P {ω | M.stock x u.toNNReal ω ≤ M.boundary u}).toReal
        ≤ ∫ u in Set.Ioc 0 M.T, (Set.Ioi t).indicator (fun u => Real.exp (-M.r * u)) u := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => ?_) gint (ae_of_all _ fun u => ?_)
          · exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
          · by_cases hu : u ∈ Set.Ioi t
            · rw [Set.indicator_of_mem hu]
              refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
            · rw [Set.indicator_of_notMem hu]
              have hemp : {ω | M.stock x u.toNNReal ω ≤ M.boundary u} = ∅ := by
                ext ω
                simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
                exact lt_of_le_of_lt (hbu u (not_lt.1 hu)) (candB_stock_pos M x hx _ ω)
              show Real.exp (-M.r * u) * (M.P {ω | M.stock x u.toNNReal ω ≤ M.boundary u}).toReal ≤ 0
              rw [hemp]; simp
      _ = ∫ u in Set.Ioc t M.T, Real.exp (-M.r * u) := by
          rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
          have hset : Set.Ioi t ∩ Set.Ioc 0 M.T = Set.Ioc t M.T := by
            ext u
            simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
            constructor
            · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith [ht.1], h3⟩
          rw [hset]
      _ = (Real.exp (-M.r * t) - Real.exp (-M.r * M.T)) / M.r := by
          rw [← intervalIntegral.integral_of_le ht.2.le, candB_integral_exp _ _ _ hr]
  have hU : M.value 0 x ≤ Real.exp (-M.r * M.T) * M.K +
      M.r * M.K * ((Real.exp (-M.r * t) - Real.exp (-M.r * M.T)) / M.r) := by
    rw [hP]
    exact add_le_add (mul_le_mul_of_nonneg_left term1 (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left term2 (mul_pos hr hK).le)
  have e : Real.exp (-M.r * M.T) * M.K +
      M.r * M.K * ((Real.exp (-M.r * t) - Real.exp (-M.r * M.T)) / M.r) =
      M.K * Real.exp (-M.r * t) := by field_simp; ring
  rw [e] at hU
  have : M.K * (1 - Real.exp (-M.r * t)) ≤ x := by linarith
  rw [hx_def] at this
  nlinarith [mul_pos hK h1e]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    M.Candidate M.boundary := by
  obtain ⟨hmono, -, hb01, -, hright⟩ := stopping_structure M
  refine ⟨?_, hmono.monotoneOn _, fun t ht => ⟨candB_pos M t ht, (hb01 t ⟨ht.1.le, ht.2⟩).2⟩⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    exact (hright 0 ht).mono (fun s hs => hs.1)
  · have hleft : ContinuousWithinAt M.boundary (Set.Iio t) t := by
      have := hmono.tendsto_nhdsLT t
      rw [candB_left M t hpos ht.2] at this
      exact this
    exact (continuousAt_iff_continuous_left_right.2
      ⟨continuousWithinAt_Iio_iff_Iic.1 hleft, hright t ht⟩).continuousWithinAt
