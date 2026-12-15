-- Prove2me | solution 1 for Arxiv2608_05214.ray_expansion_front_amplitude
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:04:25.47542+00:00
-- url     : https://prove2.me/submissions/3041c59b-df82-4475-81b8-30d027dfbcd7

import Mathlib
import Definitions.hex_30.hex_b7.Def_Arxiv2608_05214_Basic

open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

lemma op_formula (q : ℝ → ℝ) (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (τ t : ℝ) :
    schrodingerOp q (fun p : ℝ × ℝ => A (p.2 - p.1) * B (p.2 + p.1)) (τ, t)
      = 4 * deriv A (t - τ) * deriv B (t + τ) + q τ * (A (t - τ) * B (t + τ)) := by
  have hA1 : Differentiable ℝ A := hA.differentiable (by simp)
  have hB1 : Differentiable ℝ B := hB.differentiable (by simp)
  have hA' : Differentiable ℝ (deriv A) := (contDiff_infty_iff_deriv.mp hA).2.differentiable (by simp)
  have hB' : Differentiable ℝ (deriv B) := (contDiff_infty_iff_deriv.mp hB).2.differentiable (by simp)
  unfold schrodingerOp
  simp only
  have e1 : (fun t => deriv (fun t => A (t - τ) * B (t + τ)) t)
      = fun t => deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ) := by
    funext t
    have h1 : HasDerivAt (fun t => A (t - τ)) (deriv A (t - τ)) t := by
      simpa using (hA1 (t - τ)).hasDerivAt.comp_sub_const t τ
    have h2 : HasDerivAt (fun t => B (t + τ)) (deriv B (t + τ)) t := by
      simpa using (hB1 (t + τ)).hasDerivAt.comp_add_const t τ
    exact (h1.mul h2).deriv
  have e2 : (fun τ => deriv (fun τ => A (t - τ) * B (t + τ)) τ)
      = fun τ => -deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ) := by
    funext τ
    have h1 : HasDerivAt (fun τ => A (t - τ)) (-deriv A (t - τ)) τ := by
      simpa using (hA1 (t - τ)).hasDerivAt.comp_const_sub t τ
    have h2 : HasDerivAt (fun τ => B (t + τ)) (deriv B (t + τ)) τ := by
      simpa using (hB1 (t + τ)).hasDerivAt.comp_const_add t τ
    exact (h1.mul h2).deriv
  rw [e1, e2]
  have h1 : HasDerivAt (fun t => A (t - τ)) (deriv A (t - τ)) t := by
    simpa using (hA1 (t - τ)).hasDerivAt.comp_sub_const t τ
  have h2 : HasDerivAt (fun t => B (t + τ)) (deriv B (t + τ)) t := by
    simpa using (hB1 (t + τ)).hasDerivAt.comp_add_const t τ
  have h1' : HasDerivAt (fun t => deriv A (t - τ)) (deriv (deriv A) (t - τ)) t := by
    simpa using (hA' (t - τ)).hasDerivAt.comp_sub_const t τ
  have h2' : HasDerivAt (fun t => deriv B (t + τ)) (deriv (deriv B) (t + τ)) t := by
    simpa using (hB' (t + τ)).hasDerivAt.comp_add_const t τ
  have g1 : HasDerivAt (fun τ => A (t - τ)) (-deriv A (t - τ)) τ := by
    simpa using (hA1 (t - τ)).hasDerivAt.comp_const_sub t τ
  have g2 : HasDerivAt (fun τ => B (t + τ)) (deriv B (t + τ)) τ := by
    simpa using (hB1 (t + τ)).hasDerivAt.comp_const_add t τ
  have g1' : HasDerivAt (fun τ => deriv A (t - τ)) (-deriv (deriv A) (t - τ)) τ := by
    simpa using (hA' (t - τ)).hasDerivAt.comp_const_sub t τ
  have g2' : HasDerivAt (fun τ => deriv B (t + τ)) (deriv (deriv B) (t + τ)) τ := by
    simpa using (hB' (t + τ)).hasDerivAt.comp_const_add t τ
  have k1 : deriv (fun t => deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ)) t
      = deriv (deriv A) (t - τ) * B (t + τ) + deriv A (t - τ) * deriv B (t + τ)
        + (deriv A (t - τ) * deriv B (t + τ) + A (t - τ) * deriv (deriv B) (t + τ)) :=
    ((h1'.mul h2).add (h1.mul h2')).deriv
  have g1'' : HasDerivAt (fun τ => -deriv A (t - τ)) (deriv (deriv A) (t - τ)) τ := by
    have := g1'.neg
    rw [neg_neg] at this
    exact this
  have k2 : deriv (fun τ => -deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ)) τ
      = deriv (deriv A) (t - τ) * B (t + τ) + (-deriv A (t - τ)) * deriv B (t + τ)
        + (-deriv A (t - τ) * deriv B (t + τ) + A (t - τ) * deriv (deriv B) (t + τ)) :=
    ((g1''.mul g2).add (g1.mul g2')).deriv
  rw [k1, k2]
  ring

noncomputable def aa (x : ℝ) : ℝ := Real.smoothTransition (2 - x ^ 2)

lemma aa_contDiff : ContDiff ℝ ∞ aa :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma aa_zero : aa 0 = 1 := by simp [aa, Real.smoothTransition.one_of_one_le]

lemma aa_eq_zero {x : ℝ} (h : 29 / 20 ≤ |x|) : aa x = 0 := by
  unfold aa
  apply Real.smoothTransition.zero_of_nonpos
  have : (29 / 20) ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  linarith

lemma aa_nonneg (x : ℝ) : 0 ≤ aa x := Real.smoothTransition.nonneg _
lemma aa_le_one (x : ℝ) : aa x ≤ 1 := Real.smoothTransition.le_one _

lemma deriv_aa_eq_zero {x : ℝ} (h : 3 / 2 ≤ |x|) : deriv aa x = 0 := by
  have : aa =ᶠ[𝓝 x] fun _ => 0 := by
    have ho : IsOpen {y : ℝ | 29 / 20 < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds (show 29 / 20 < |x| by linarith)] with y hy
    have hy' : 29 / 20 < |y| := hy
    exact aa_eq_zero (by linarith)
  rw [this.deriv_eq]; simp

lemma deriv_aa_zero : deriv aa 0 = 0 := by
  have : aa =ᶠ[𝓝 (0:ℝ)] fun _ => 1 := by
    have ho : IsOpen {y : ℝ | y ^ 2 < 1} := isOpen_lt (continuous_pow 2) continuous_const
    filter_upwards [ho.mem_nhds (by norm_num)] with y hy
    unfold aa
    have hy' : y ^ 2 < 1 := hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [this.deriv_eq]; simp

lemma deriv_aa_contDiff : ContDiff ℝ ∞ (deriv aa) := (contDiff_infty_iff_deriv.mp aa_contDiff).2

lemma deriv_scale (ε x : ℝ) (hε : 0 < ε) : deriv (fun x => aa (x / ε)) x = deriv aa (x / ε) / ε := by
  have h : HasDerivAt (fun x => aa (x / ε)) (deriv aa (x / ε) * (1 / ε)) x := by
    have h1 : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
    have h2 : HasDerivAt aa (deriv aa (x / ε)) (x / ε) := ((aa_contDiff.differentiable (by simp)) (x / ε)).hasDerivAt
    have h3 := h2.comp x h1
    exact h3
  rw [h.deriv]; ring

lemma inner_subst (f : ℝ → ℝ) (τ ε : ℝ) (hε : 0 < ε) :
    ∫ t, f t = ε * ∫ s, f (τ + ε * s) := by
  have h1 : ∫ t, f t = ∫ w, f (τ + w) := (integral_add_left_eq_self (fun t => f t) τ).symm
  have h2 := Measure.integral_comp_mul_left (fun w => f (τ + w)) ε
  rw [h1]
  simp only [smul_eq_mul, abs_inv, abs_of_pos hε] at h2
  rw [h2]; field_simp

lemma exists_M (b : ℝ → ℝ) (hbc : HasCompactSupport b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, M < |x| → b x = 0 ∧ deriv b x = 0 := by
  obtain ⟨M, hM⟩ := hbc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have hx' : x ∉ tsupport b := fun h => by
    have := hM h
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact absurd hx (not_lt.2 (this.trans (le_max_left _ _)))
  refine ⟨image_eq_zero_of_notMem_tsupport hx', ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun h => hx' (tsupport_deriv_subset h))

section Lim
variable (g1 : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (b : ℝ → ℝ)

noncomputable def Phi' (ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  g1 (x.1, x.1 + ε * x.2) * (4 * deriv aa x.2 * deriv b (x.1 + ε * x.2 + x.1)
    + ε * q x.1 * (aa x.2 * b (x.1 + ε * x.2 + x.1)))

noncomputable def Phi (ε : ℝ) (x : ℝ × ℝ) : ℝ := {x : ℝ × ℝ | 0 < x.2}.indicator (Phi' g1 q b ε) x

variable {g1 q b}

lemma Phi'_cont (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b) :
    Continuous (fun y : ℝ × (ℝ × ℝ) => Phi' g1 q b y.1 y.2) := by
  have hb1 : Continuous b := hb.continuous
  have hb2 : Continuous (deriv b) := (contDiff_infty_iff_deriv.mp hb).2.continuous
  have ha1 : Continuous aa := aa_contDiff.continuous
  have ha2 : Continuous (deriv aa) := deriv_aa_contDiff.continuous
  unfold Phi'
  fun_prop


lemma Phi'_zero_outside (M : ℝ) (hM : ∀ x, M < |x| → b x = 0 ∧ deriv b x = 0) (hM0 : 0 ≤ M)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1) {x : ℝ × ℝ} (hx0 : 0 < x.2)
    (hx : x ∉ Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (0:ℝ) 2) : Phi' g1 q b ε x = 0 := by
  obtain ⟨τ, s⟩ := x
  simp only at hx0
  unfold Phi'
  simp only
  by_cases hs : 2 < s
  · have h1 : deriv aa s = 0 := deriv_aa_eq_zero (by rw [abs_of_pos hx0]; linarith)
    have h2 : aa s = 0 := aa_eq_zero (by rw [abs_of_pos hx0]; linarith)
    simp [h1, h2]
  · have hτ : M + 2 < |τ| := by
      by_contra hcon
      apply hx
      refine ⟨⟨?_, ?_⟩, ⟨hx0.le, not_lt.1 hs⟩⟩ <;> simp only <;>
        linarith [abs_le.1 (not_lt.1 hcon)]
    have hb : M < |τ + ε * s + τ| := by
      have : ε * s ≤ 2 := by nlinarith [hε.1, hε.2, not_lt.1 hs]
      have : 0 ≤ ε * s := by nlinarith [hε.1, hx0]
      rcases le_abs'.1 hτ.le with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨h1, h2⟩ := hM _ hb
    simp [h1, h2]

lemma Phi_bound (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ × ℝ,
      ‖Phi g1 q b ε x‖ ≤ (Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (0:ℝ) 2).indicator (fun _ => C) x := by
  obtain ⟨M, hM0, hM⟩ := exists_M b hbc
  have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (0:ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (Phi'_cont hg hq hb).continuousOn
  refine ⟨M, max C0 0, hM0, le_max_right _ _, fun ε hε x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (0:ℝ) 2
  · rw [Set.indicator_of_mem hx]
    refine (norm_indicator_le_norm_self _ _).trans ((hC0 (ε, x) ⟨hε, hx⟩).trans (le_max_left _ _))
  · rw [Set.indicator_of_notMem hx]
    unfold Phi
    by_cases h0 : 0 < x.2
    · rw [Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | 0 < x.2} from h0),
        Phi'_zero_outside M hM hM0 hε h0 hx]; simp
    · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | 0 < x.2} from h0)]; simp


lemma Phi_aesm (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b) (ε : ℝ) :
    AEStronglyMeasurable (Phi g1 q b ε) volume := by
  have hc : Continuous (Phi' g1 q b ε) :=
    (Phi'_cont hg hq hb).comp (continuous_const.prodMk continuous_id)
  exact hc.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_snd)

lemma Phi_integrable (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
      Integrable ((Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (0:ℝ) 2).indicator (fun _ : ℝ × ℝ => C)) ∧
      (∀ ε ∈ Set.Icc (0:ℝ) 1, Integrable (Phi g1 q b ε)) ∧
      Tendsto (fun ε => ∫ x, Phi g1 q b ε x) (𝓝[>] 0) (𝓝 (∫ x, Phi g1 q b 0 x)) := by
  obtain ⟨M, C, hM0, hC0, hbd⟩ := Phi_bound hg hq hb hbc
  have hint : Integrable ((Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (0:ℝ) 2).indicator
      (fun _ : ℝ × ℝ => C)) := by
    rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine ⟨M, C, hM0, hC0, hint, fun ε hε => ?_, ?_⟩
  · exact Integrable.mono' hint (Phi_aesm hg hq hb ε) (Eventually.of_forall (hbd ε hε))
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint ?_
    · exact Eventually.of_forall (fun ε => Phi_aesm hg hq hb ε)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε hε
      exact Eventually.of_forall (hbd ε ⟨hε.1.le, hε.2.le⟩)
    · refine Eventually.of_forall (fun x => ?_)
      unfold Phi
      by_cases h0 : 0 < x.2
      · simp only [Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | 0 < x.2} from h0)]
        exact ((Phi'_cont hg hq hb).comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · simp only [Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | 0 < x.2} from h0)]
        exact tendsto_const_nhds


lemma integral_deriv_aa : ∫ s in Set.Ioi (0:ℝ), deriv aa s = -1 := by
  have hint : IntegrableOn (deriv aa) (Set.Ioi 0) := by
    have hc : Continuous (deriv aa) := deriv_aa_contDiff.continuous
    have hs : HasCompactSupport (deriv aa) := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2))
      intro x hx
      apply deriv_aa_eq_zero
      by_contra h
      apply hx
      rw [not_le, abs_lt] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact (hc.integrable_of_hasCompactSupport hs).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := aa) (f' := deriv aa) (a := 0) (m := 0)
    (fun x _ => (aa_contDiff.differentiable (by simp) x).hasDerivAt) hint (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      exact (aa_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)).symm)
  rw [h, aa_zero]; norm_num

lemma Phi_zero_integral (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) :
    ∫ x, Phi g1 q b 0 x = -4 * ∫ τ, g1 (τ, τ) * deriv b (2 * τ) := by
  obtain ⟨M, C, hM0, hC0, -, hint, -⟩ := Phi_integrable hg hq hb hbc
  have hi := hint 0 ⟨le_refl _, zero_le_one⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have : ∀ τ : ℝ, ∫ s, Phi g1 q b 0 (τ, s) = -4 * (g1 (τ, τ) * deriv b (2 * τ)) := by
    intro τ
    have e : (fun s => Phi g1 q b 0 (τ, s)) = (Set.Ioi (0:ℝ)).indicator
        (fun s => (4 * g1 (τ, τ) * deriv b (2 * τ)) * deriv aa s) := by
      funext s
      unfold Phi Phi'
      by_cases h0 : 0 < s
      · simp only [Set.indicator_of_mem (show (τ, s) ∈ {x : ℝ × ℝ | 0 < x.2} from h0),
          Set.indicator_of_mem (show s ∈ Set.Ioi (0:ℝ) from h0)]
        have : τ + 0 * s + τ = 2 * τ := by ring
        rw [this]
        simp only [zero_mul, add_zero, mul_zero]
        ring
      · simp only [Set.indicator_of_notMem (show (τ, s) ∉ {x : ℝ × ℝ | 0 < x.2} from h0),
          Set.indicator_of_notMem (show s ∉ Set.Ioi (0:ℝ) from h0)]
    rw [e, integral_indicator measurableSet_Ioi, integral_const_mul, integral_deriv_aa]
    ring
  simp_rw [this]
  rw [integral_const_mul]


variable (g1 q b) in
noncomputable def Fe (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  g1 p * (4 * (deriv aa ((p.2 - p.1) / ε) / ε) * deriv b (p.2 + p.1)
    + q p.1 * (aa ((p.2 - p.1) / ε) * b (p.2 + p.1)))

lemma Fe_cont (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b) (ε : ℝ) :
    Continuous (Fe g1 q b ε) := by
  have hb1 : Continuous b := hb.continuous
  have hb2 : Continuous (deriv b) := (contDiff_infty_iff_deriv.mp hb).2.continuous
  have ha1 : Continuous aa := aa_contDiff.continuous
  have ha2 : Continuous (deriv aa) := deriv_aa_contDiff.continuous
  unfold Fe
  fun_prop

lemma Fe_support (M : ℝ) (hM : ∀ x, M < |x| → b x = 0 ∧ deriv b x = 0) (hM0 : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {p : ℝ × ℝ}
    (hp : p ∉ Set.Icc (-(M + 2)) (M + 2) ×ˢ Set.Icc (-(M + 2)) (M + 2)) : Fe g1 q b ε p = 0 := by
  obtain ⟨τ, t⟩ := p
  unfold Fe
  simp only
  by_cases h1 : 3 / 2 ≤ |(t - τ) / ε|
  · have e1 : deriv aa ((t - τ) / ε) = 0 := deriv_aa_eq_zero h1
    have e2 : aa ((t - τ) / ε) = 0 := aa_eq_zero (by linarith)
    simp [e1, e2]
  · by_cases h2 : M < |t + τ|
    · obtain ⟨e1, e2⟩ := hM _ h2
      simp [e1, e2]
    · exfalso
      apply hp
      rw [not_le] at h1
      rw [not_lt] at h2
      have h3 : |t - τ| < 3 / 2 * ε := by
        rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at h1; linarith
      rw [abs_lt] at h3
      have h2' := abs_le.1 h2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h3.1, h3.2, h2'.1, h2'.2]

lemma Fe_integral (hg : Continuous g1) (hq : Continuous q) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ p in {p : ℝ × ℝ | p.1 < p.2}, Fe g1 q b ε p = ∫ x, Phi g1 q b ε x := by
  obtain ⟨M, hM0, hM⟩ := exists_M b hbc
  obtain ⟨M', C, hM0', hC0, -, hint, -⟩ := Phi_integrable hg hq hb hbc
  have hPhi := hint ε ⟨hε.le, hε1⟩
  have hFc : HasCompactSupport (Fe g1 q b ε) := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc)
    intro p hp
    exact Fe_support M hM hM0 hε hε1 hp
  have hFi : Integrable (Fe g1 q b ε) := (Fe_cont hg hq hb ε).integrable_of_hasCompactSupport hFc
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  rw [← integral_indicator hS]
  have hIi : Integrable ({p : ℝ × ℝ | p.1 < p.2}.indicator (Fe g1 q b ε)) := hFi.indicator hS
  rw [Measure.volume_eq_prod] at hIi hPhi ⊢
  rw [integral_prod _ hIi, integral_prod _ hPhi]
  congr 1
  funext τ
  have key : ∀ s : ℝ, Phi g1 q b ε (τ, s)
      = ε * {p : ℝ × ℝ | p.1 < p.2}.indicator (Fe g1 q b ε) (τ, τ + ε * s) := by
    intro s
    unfold Phi
    by_cases h0 : 0 < s
    · have hm : (τ, τ + ε * s) ∈ {p : ℝ × ℝ | p.1 < p.2} := by
        show τ < τ + ε * s
        nlinarith
      rw [Set.indicator_of_mem (show (τ, s) ∈ {x : ℝ × ℝ | 0 < x.2} from h0),
        Set.indicator_of_mem hm]
      unfold Phi' Fe
      simp only
      have e : (τ + ε * s - τ) / ε = s := by field_simp; ring
      rw [e]
      field_simp
    · have hm : (τ, τ + ε * s) ∉ {p : ℝ × ℝ | p.1 < p.2} := by
        show ¬ τ < τ + ε * s
        nlinarith [not_lt.1 h0]
      rw [Set.indicator_of_notMem (show (τ, s) ∉ {x : ℝ × ℝ | 0 < x.2} from h0),
        Set.indicator_of_notMem hm]
      simp
  simp_rw [key]
  rw [integral_const_mul]
  exact inner_subst (fun t => {p : ℝ × ℝ | p.1 < p.2}.indicator (Fe g1 q b ε) (τ, t)) τ ε hε

end Lim

lemma chi_test {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsTestFunction (fun p : ℝ × ℝ => aa ((p.2 - p.1) / ε) * b (p.2 + p.1)) := by
  obtain ⟨M, hM0, hM⟩ := exists_M b hbc
  constructor
  · have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 - p.1) / ε) := by fun_prop
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 + p.1) := by fun_prop
    exact (aa_contDiff.comp h1).mul (hb.comp h2)
  · apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc (s := Set.Icc (-(M + 2)) (M + 2))
      (t := Set.Icc (-(M + 2)) (M + 2)))
    rintro ⟨τ, t⟩ hp
    simp only
    by_cases h1 : 29 / 20 ≤ |(t - τ) / ε|
    · simp [aa_eq_zero h1]
    · by_cases h2 : M < |t + τ|
      · simp [(hM _ h2).1]
      · exfalso
        apply hp
        rw [not_le] at h1
        rw [not_lt] at h2
        have h3 : |t - τ| < 29 / 20 * ε := by
          rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at h1; linarith
        rw [abs_lt] at h3
        have h2' := abs_le.1 h2
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h3.1, h3.2, h2'.1, h2'.2]

lemma key_identity (q : ℝ → ℝ) (hq : Continuous q) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ)
    (hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2})
    (hg : IsDeltaFrontSolution q g {p : ℝ × ℝ | p.1 < p.2} Set.univ)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∫ τ, q τ * b (2 * τ) = 4 * ∫ τ, g (τ, τ) * deriv b (2 * τ) := by
  set g1 : ℝ × ℝ → ℝ := fun p => g (p.1, max p.1 p.2) with hg1def
  have hg1 : Continuous g1 :=
    hgc.comp_continuous (by fun_prop) (fun p => show p.1 ≤ max p.1 p.2 from le_max_left _ _)
  have hid : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ τ, q τ * b (2 * τ)) + ∫ x, Phi g1 q b ε x = 0 := by
    intro ε hε hε1
    have h := hg _ (chi_test hb hbc hε hε1) (Set.subset_univ _)
    have hA : ContDiff ℝ ∞ (fun x : ℝ => aa (x / ε)) := aa_contDiff.comp (by fun_prop)
    have e1 : ∀ p : ℝ × ℝ, schrodingerOp q (fun p : ℝ × ℝ => aa ((p.2 - p.1) / ε) * b (p.2 + p.1)) p
        = 4 * (deriv aa ((p.2 - p.1) / ε) / ε) * deriv b (p.2 + p.1)
          + q p.1 * (aa ((p.2 - p.1) / ε) * b (p.2 + p.1)) := by
      rintro ⟨τ, t⟩
      have := op_formula q (fun x => aa (x / ε)) b hA hb τ t
      simp only at this ⊢
      rw [this, deriv_scale ε _ hε]
    have e2 : (∫ τ, schrodingerOp q (fun p : ℝ × ℝ => aa ((p.2 - p.1) / ε) * b (p.2 + p.1)) (τ, τ))
        = ∫ τ, q τ * b (2 * τ) := by
      congr 1; funext τ
      rw [e1]
      simp only [sub_self, zero_div, aa_zero, deriv_aa_zero, mul_zero, zero_mul, zero_add, one_mul]
      rw [show τ + τ = 2 * τ by ring]
    have e3 : (∫ p in {p : ℝ × ℝ | p.1 < p.2}, g p * schrodingerOp q
        (fun p : ℝ × ℝ => aa ((p.2 - p.1) / ε) * b (p.2 + p.1)) p)
        = ∫ p in {p : ℝ × ℝ | p.1 < p.2}, Fe g1 q b ε p := by
      apply setIntegral_congr_fun (measurableSet_lt measurable_fst measurable_snd)
      intro p hp
      have hp' : p.1 < p.2 := hp
      simp only [hg1def, Fe]
      rw [e1, max_eq_right hp'.le]
    rw [e2, e3, Fe_integral hg1 hq hb hbc hε hε1] at h
    exact h
  obtain ⟨M, C, hM0, hC0, -, -, hlim⟩ := Phi_integrable hg1 hq hb hbc
  have h1 : Tendsto (fun ε => ∫ x, Phi g1 q b ε x) (𝓝[>] 0) (𝓝 (-∫ τ, q τ * b (2 * τ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε hε
    have := hid ε hε.1 hε.2.le
    linarith
  have h2 := tendsto_nhds_unique hlim h1
  rw [Phi_zero_integral hg1 hq hb hbc] at h2
  have h3 : ∫ τ, g1 (τ, τ) * deriv b (2 * τ) = ∫ τ, g (τ, τ) * deriv b (2 * τ) := by
    congr 1; funext τ; simp [hg1def]
  rw [h3] at h2
  linarith

lemma exists_primitive (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hint : ∫ x, ψ x = 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∀ τ, deriv b (2 * τ) = ψ τ := by
  obtain ⟨K, hK0, hK⟩ := exists_M ψ hψc
  set L : ℝ := 2 * K + 2 with hL
  set b : ℝ → ℝ := fun x => ∫ y in (-L)..x, ψ (y / 2) with hb
  have hcont : Continuous (fun y : ℝ => ψ (y / 2)) := hψ.continuous.comp (by fun_prop)
  have hd : ∀ x, HasDerivAt b (ψ (x / 2)) x := fun x =>
    (hcont.integral_hasStrictDerivAt (-L) x).hasDerivAt
  have hdb : deriv b = fun x => ψ (x / 2) := funext fun x => (hd x).deriv
  have hz : ∀ y, L ≤ |y| → ψ (y / 2) = 0 := by
    intro y hy
    refine (hK _ ?_).1
    rw [abs_div, abs_two]; linarith
  refine ⟨b, ?_, ?_, fun τ => ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [hdb]; exact hψ.comp (by fun_prop)
  · apply HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L))
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    simp only [hb]
    rcases hx with hx | hx
    · rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro y hy
        rw [Set.uIcc_of_ge hx.le] at hy
        exact hz y (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.1, hy.2])
    · rw [intervalIntegral.integral_of_le (by linarith)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · have := Measure.integral_comp_mul_left ψ (1/2 : ℝ)
        have e : ∀ y : ℝ, ψ (y / 2) = ψ (1/2 * y) := fun y => by ring_nf
        simp_rw [e]
        rw [this, hint]; simp
      · intro y hy
        apply hz
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with hy | hy
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [hdb]; simp

lemma const_of_weak (H : ℝ → ℝ) (hH : Continuous H)
    (h : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → ∫ τ, H τ * deriv b (2 * τ) = 0) :
    ∃ c, ∀ τ, H τ = c := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ψ0 : ℝ → ℝ := f.normed volume with hψ0
  have hψ0s : ContDiff ℝ ∞ ψ0 := f.contDiff_normed
  have hψ0c : HasCompactSupport ψ0 := f.hasCompactSupport_normed
  have hψ0i : ∫ x, ψ0 x = 1 := f.integral_normed
  have hint : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Integrable ψ :=
    fun ψ hψ hψc => hψ.continuous.integrable_of_hasCompactSupport hψc
  have hintH : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Integrable (fun x => H x * ψ x) :=
    fun ψ hψ hψc => (hH.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  refine ⟨∫ x, H x * ψ0 x, ?_⟩
  set c := ∫ x, H x * ψ0 x with hc
  have hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ψ x • (H x - c) = 0 := by
    intro ψ hψ hψc
    set ψ1 : ℝ → ℝ := fun x => ψ x - (∫ y, ψ y) * ψ0 x with hψ1
    have h1s : ContDiff ℝ ∞ ψ1 := hψ.sub (contDiff_const.mul hψ0s)
    have h1c : HasCompactSupport ψ1 := hψc.sub (hψ0c.mul_left)
    have h1i : ∫ x, ψ1 x = 0 := by
      simp only [hψ1]
      rw [integral_sub (hint ψ hψ hψc) ((hint ψ0 hψ0s hψ0c).const_mul _), integral_const_mul, hψ0i]
      ring
    obtain ⟨b, hbs, hbc, hbd⟩ := exists_primitive ψ1 h1s h1c h1i
    have := h b hbs hbc
    simp_rw [hbd] at this
    have e : ∀ x, H x * ψ1 x = H x * ψ x - (∫ y, ψ y) * (H x * ψ0 x) := fun x => by
      simp only [hψ1]; ring
    simp_rw [e] at this
    rw [integral_sub (hintH ψ hψ hψc) ((hintH ψ0 hψ0s hψ0c).const_mul _), integral_const_mul] at this
    have e2 : ∀ x, ψ x • (H x - c) = H x * ψ x - c * ψ x := fun x => by
      simp only [smul_eq_mul]; ring
    simp_rw [e2]
    rw [integral_sub (hintH ψ hψ hψc) ((hint ψ hψ hψc).const_mul _), integral_const_mul]
    rw [← hc] at this
    linarith
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), (H x - c) = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hH.sub continuous_const).locallyIntegrable) hw
  have := (Continuous.ae_eq_iff_eq (μ := volume) (hH.sub continuous_const) continuous_const).1 hae
  intro τ
  have := congrFun this τ
  simp at this
  linarith


lemma q_nonpos (q : ℝ → ℝ) (hq : Continuous q) (hsupp : Function.support q ⊆ Set.Ici 0) :
    ∀ s : ℝ, s ≤ 0 → q s = 0 := by
  have hneg : ∀ s : ℝ, s < 0 → q s = 0 := by
    intro s hs
    by_contra h
    exact absurd (hsupp (Function.mem_support.2 h)) (by simp; linarith)
  intro s hs
  rcases hs.lt_or_eq with h | h
  · exact hneg s h
  · subst h
    have h1 : Tendsto q (𝓝[<] 0) (𝓝 (q 0)) := hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto q (𝓝[<] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hneg x hx).symm
    exact tendsto_nhds_unique h1 h2

lemma cs_scale (f : ℝ → ℝ) (hf : HasCompactSupport f) : HasCompactSupport (fun τ => f (2 * τ)) :=
  hf.comp_isClosedEmbedding (g := fun τ : ℝ => 2 * τ)
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isClosedEmbedding

theorem solution (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hsupp : Function.support q ⊆ Set.Ici 0)
    (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R) :
    ∀ τ : ℝ, g (τ, τ) = -(1 / 2) * (∫ s in (0 : ℝ)..τ, q s) ∧
      HasDerivAt (fun σ => g (σ, σ)) (-(q τ / 2)) τ := by
  obtain ⟨hgc2, hgd, hfree, hR⟩ := hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hgc2.continuousOn
  have hqc : Continuous q := hq.continuous
  set Q : ℝ → ℝ := fun τ => ∫ s in (0:ℝ)..τ, q s with hQdef
  have hQ : ∀ τ, HasDerivAt Q (q τ) τ := fun τ => (hqc.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun τ => (hQ τ).continuousAt
  have hG : Continuous (fun τ : ℝ => g (τ, τ)) :=
    hgc.comp_continuous (by fun_prop) (fun τ => show τ ≤ τ from le_refl _)
  set H : ℝ → ℝ := fun τ => g (τ, τ) + Q τ / 2 with hHdef
  have hHc : Continuous H := hG.add (hQc.div_const 2)
  have hweak : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∫ τ, H τ * deriv b (2 * τ) = 0 := by
    intro b hb hbc
    have key := key_identity q hqc g R hgc hgd b hb hbc
    have hb1 : Differentiable ℝ b := hb.differentiable (by simp)
    have hb2 : Continuous (deriv b) := (contDiff_infty_iff_deriv.mp hb).2.continuous
    have hb2c : HasCompactSupport (deriv b) := hbc.deriv
    have hbs : HasCompactSupport (fun τ => b (2 * τ)) := cs_scale b hbc
    have hbs' : HasCompactSupport (fun τ => deriv b (2 * τ)) := cs_scale _ hb2c
    have hc1 : Continuous (fun τ => b (2 * τ)) := hb.continuous.comp (by fun_prop)
    have hc2 : Continuous (fun τ => deriv b (2 * τ)) := hb2.comp (by fun_prop)
    have i1 : Integrable (fun τ => g (τ, τ) * deriv b (2 * τ)) :=
      (hG.mul hc2).integrable_of_hasCompactSupport hbs'.mul_left
    have i2 : Integrable (fun τ => Q τ * deriv b (2 * τ)) :=
      (hQc.mul hc2).integrable_of_hasCompactSupport hbs'.mul_left
    have i3 : Integrable (fun τ => q τ * b (2 * τ)) :=
      (hqc.mul hc1).integrable_of_hasCompactSupport hbs.mul_left
    have ibp : ∫ τ, Q τ * (deriv b (2 * τ) * 2) = -∫ τ, q τ * b (2 * τ) := by
      have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := Q) (v := fun τ => b (2 * τ))
        (u' := q) (v' := fun τ => deriv b (2 * τ) * 2) (fun x _ => hQ x)
        (fun x _ => by
          have h1 : HasDerivAt (fun τ : ℝ => 2 * τ) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
          have h2 : HasDerivAt b (deriv b (2 * x)) (2 * x) := (hb1 (2 * x)).hasDerivAt
          exact h2.comp x h1)
        (by
          have : (Q * fun τ => deriv b (2 * τ) * 2) = fun τ => (Q τ * deriv b (2 * τ)) * 2 := by
            funext τ; simp [mul_assoc]
          rw [this]; exact i2.mul_const 2)
        (by
          have : (q * fun τ => b (2 * τ)) = fun τ => q τ * b (2 * τ) := rfl
          rw [this]; exact i3)
        (by
          exact ((hQc.mul hc1).integrable_of_hasCompactSupport hbs.mul_left))
      simpa using this
    have e : ∀ τ, H τ * deriv b (2 * τ) = g (τ, τ) * deriv b (2 * τ) + (1 / 4) * (Q τ * (deriv b (2 * τ) * 2)) := by
      intro τ; simp only [hHdef]; ring
    simp_rw [e]
    rw [integral_add i1 ((i2.mul_const 2).const_mul (1 / 4) |>.congr (Eventually.of_forall fun τ => by simp only; ring)),
      integral_const_mul, ibp]
    linarith
  obtain ⟨c, hc⟩ := const_of_weak H hHc hweak
  have hc0 : c = 0 := by
    have h1 := hc (-1)
    have e1 : g (-1, -1) = 0 := by
      have := hfree (-1) (-1) (by norm_num) le_rfl
      rw [this]; exact hR _ (by norm_num)
    have e2 : Q (-1) = 0 := by
      simp only [hQdef]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro s hs
        rw [Set.uIcc_of_ge (by norm_num)] at hs
        exact q_nonpos q hqc hsupp s (by linarith [hs.2])
    simp only [hHdef, e1, e2] at h1
    linarith
  have hGeq : ∀ τ, g (τ, τ) = -(1 / 2) * Q τ := by
    intro τ
    have := hc τ
    simp only [hHdef, hc0] at this
    linarith
  intro τ
  refine ⟨hGeq τ, ?_⟩
  have : (fun σ => g (σ, σ)) = fun σ => -(1 / 2) * Q σ := funext hGeq
  rw [this]
  have := (hQ τ).const_mul (-(1 / 2))
  have h2 : -(q τ / 2) = -(1 / 2) * q τ := by ring
  rw [h2]; exact this
