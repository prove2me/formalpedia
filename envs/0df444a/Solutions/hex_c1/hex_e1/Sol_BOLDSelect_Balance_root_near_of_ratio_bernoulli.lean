-- Prove2me | solution 1 for BOLDSelect.Balance.root_near_of_ratio_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:02:57.344363+00:00
-- url     : https://prove2.me/submissions/e0318747-5020-4985-9589-cb4083508162

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

noncomputable def berC (θ : ℝ) : ℝ := max 0 (min 1 θ)

lemma berC_mem (θ : ℝ) : 0 ≤ berC θ ∧ berC θ ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma ber_Z_pos (c l : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) : 0 < 1 - c + c * Real.exp l := by
  rcases lt_or_eq_of_le hc.2 with h | h
  · have := Real.exp_pos l; nlinarith
  · subst h; simp [Real.exp_pos]

lemma ber_logMGF (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (l : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF
      (ENNReal.ofReal (1 - c) • Measure.dirac (0 : ℝ) + ENNReal.ofReal c • Measure.dirac (1 : ℝ)) id l
      = ((Real.log (1 - c + c * Real.exp l) : ℝ) : EReal) := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
  simp only [id, mul_zero, Real.exp_zero, mul_one, ENNReal.ofReal_one, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hc.1, ← ENNReal.ofReal_add (by linarith [hc.2]) (by
    have := Real.exp_pos l; nlinarith [hc.1])]
  rw [ENNReal.log_ofReal_of_pos (ber_Z_pos c l hc)]

lemma ber_rateI {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ) :
    rateI Fam x u θ = ⨆ l : ℝ, ((l * u - Real.log (1 - berC θ + berC θ * Real.exp l) : ℝ) : EReal) := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  congr 1; funext l
  rw [hFam, ber_logMGF _ (berC_mem θ), ← EReal.coe_sub]

lemma ber_top_of_lt (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (u : ℝ) (hu : u < 0) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  -- take l negative and large
  set l := (|y| + 1) / u with hl
  have hlneg : l < 0 := div_neg_of_pos_of_neg (by positivity) hu
  refine lt_of_lt_of_le ?_ (le_iSup _ l)
  refine EReal.coe_lt_coe_iff.mpr ?_
  have hZ : 1 - c + c * Real.exp l ≤ 1 := by
    have := (Real.exp_lt_one_iff.mpr hlneg).le
    nlinarith [hc.1]
  have hlog : Real.log (1 - c + c * Real.exp l) ≤ 0 :=
    Real.log_nonpos (ber_Z_pos c l hc).le hZ
  have : l * u = |y| + 1 := by rw [hl, div_mul_cancel₀ _ hu.ne]
  have := le_abs_self y
  linarith

lemma ber_top_of_gt (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (u : ℝ) (hu : 1 < u) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set l := (|y| + 1) / (u - 1) with hl
  have hlpos : 0 < l := div_pos (by positivity) (by linarith)
  refine lt_of_lt_of_le ?_ (le_iSup _ l)
  refine EReal.coe_lt_coe_iff.mpr ?_
  have hZ : 1 - c + c * Real.exp l ≤ Real.exp l := by
    have := Real.one_lt_exp_iff.2 hlpos |>.le
    nlinarith [hc.1, hc.2]
  have hlog : Real.log (1 - c + c * Real.exp l) ≤ l := by
    have := Real.log_le_log (ber_Z_pos c l hc) hZ
    rwa [Real.log_exp] at this
  have : l * (u - 1) = |y| + 1 := by rw [hl, div_mul_cancel₀ _ (by linarith : u - 1 ≠ 0)]
  have := le_abs_self y
  nlinarith

lemma ber_top_c0 (u : ℝ) (hu : 0 < u) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - 0 + 0 * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / u))
  refine EReal.coe_lt_coe_iff.mpr ?_
  simp only [sub_zero, zero_mul, add_zero, Real.log_one]
  rw [div_mul_cancel₀ _ hu.ne']
  have := le_abs_self y; linarith

lemma ber_top_c1 (u : ℝ) (hu : u < 1) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - 1 + 1 * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ (-(|y| + 1) / (1 - u)))
  refine EReal.coe_lt_coe_iff.mpr ?_
  simp only [sub_self, one_mul, zero_add, Real.log_exp]
  have h1 : 0 < 1 - u := by linarith
  have : -(|y| + 1) / (1 - u) * u - -(|y| + 1) / (1 - u) = |y| + 1 := by field_simp; ring
  rw [this]
  have := le_abs_self y; linarith

/-- the effective domain of the clamped Bernoulli family is inside `(0,1) × (0,1)` -/
lemma ber_effDom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ)
    (h : (u, θ) ∈ effDom Fam x) : (0 < u ∧ u < 1) ∧ (0 < θ ∧ θ < 1) := by
  unfold effDom at h
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
  obtain ⟨ε, hε, hb⟩ := h
  have fin : ∀ u', |u' - u| < ε → rateI Fam x u' θ ≠ ⊤ := by
    intro u' hu'
    have : (u', θ) ∈ Metric.ball (u, θ) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt hu' hε
    exact hb this
  have hu0 : 0 < u := by
    by_contra h0; push Not at h0
    apply fin (u - ε / 2) (by rw [show u - ε / 2 - u = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]; linarith)
    rw [ber_rateI Fam hFam]; exact ber_top_of_lt _ (berC_mem θ) _ (by linarith)
  have hu1 : u < 1 := by
    by_contra h1; push Not at h1
    apply fin (u + ε / 2) (by rw [show u + ε / 2 - u = ε / 2 by ring,
      abs_of_pos (by positivity)]; linarith)
    rw [ber_rateI Fam hFam]; exact ber_top_of_gt _ (berC_mem θ) _ (by linarith)
  have fu := fin u (by simp [hε])
  rw [ber_rateI Fam hFam] at fu
  refine ⟨⟨hu0, hu1⟩, ?_, ?_⟩
  · by_contra h0; push Not at h0
    have : berC θ = 0 := by unfold berC; rw [min_eq_right (by linarith)]; exact max_eq_left h0
    rw [this] at fu; exact fu (ber_top_c0 u hu0)
  · by_contra h1; push Not at h1
    have : berC θ = 1 := by unfold berC; rw [min_eq_left h1]; exact max_eq_right zero_le_one
    rw [this] at fu; exact fu (ber_top_c1 u hu1)

/-- binary relative entropy -/
noncomputable def berK (u c : ℝ) : ℝ :=
  u * (Real.log u - Real.log c) + (1 - u) * (Real.log (1 - u) - Real.log (1 - c))

lemma ber_sup_eq (c u : ℝ) (hc : 0 < c ∧ c < 1) (hu : 0 < u ∧ u < 1) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal)) = ((berK u c : ℝ) : EReal) := by
  have hc' : 0 ≤ c ∧ c ≤ 1 := ⟨hc.1.le, hc.2.le⟩
  have hc0 : 0 < c := hc.1
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  apply le_antisymm
  · refine iSup_le fun l => EReal.coe_le_coe_iff.mpr ?_
    set Z := 1 - c + c * Real.exp l with hZdef
    have hZ : 0 < Z := ber_Z_pos c l hc'
    have he := Real.exp_pos l
    set A := c * Real.exp l / Z with hA
    set B := (1 - c) / Z with hB
    have hA0 : 0 < A := by positivity
    have hB0 : 0 < B := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < A / u by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < B / (1 - u) by positivity)
    have lA : Real.log A = Real.log c + l - Real.log Z := by
      rw [hA, Real.log_div (by positivity) hZ.ne', Real.log_mul hc0.ne' he.ne', Real.log_exp]
    have lB : Real.log B = Real.log (1 - c) - Real.log Z := by
      rw [hB, Real.log_div hc1.ne' hZ.ne']
    rw [Real.log_div hA0.ne' hu0.ne', lA] at h1
    rw [Real.log_div hB0.ne' hu1.ne', lB] at h2
    have k1 := mul_le_mul_of_nonneg_left h1 hu0.le
    have k2 := mul_le_mul_of_nonneg_left h2 hu1.le
    have e1 : u * (A / u - 1) = A - u := by field_simp
    have e2 : (1 - u) * (B / (1 - u) - 1) = B - (1 - u) := by field_simp
    have e3 : A + B = 1 := by
      rw [hA, hB, ← add_div, div_eq_one_iff_eq hZ.ne', hZdef]; ring
    unfold berK
    nlinarith [e1, e2, e3]
  · set l := Real.log (u * (1 - c) / (c * (1 - u))) with hl
    have hq : 0 < u * (1 - c) / (c * (1 - u)) := by positivity
    refine le_of_eq_of_le ?_ (le_iSup _ l)
    refine congrArg _ ?_
    have hel : Real.exp l = u * (1 - c) / (c * (1 - u)) := Real.exp_log hq
    have hZ : 1 - c + c * Real.exp l = (1 - c) / (1 - u) := by
      rw [hel]; field_simp; ring
    have hlv : l = Real.log u + Real.log (1 - c) - Real.log c - Real.log (1 - u) := by
      rw [hl, Real.log_div (by positivity) (by positivity), Real.log_mul hu0.ne' hc1.ne',
        Real.log_mul hc0.ne' hu1.ne']; ring
    rw [hZ, Real.log_div hc1.ne' hu1.ne', hlv]
    unfold berK
    ring

lemma ber_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ)
    (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateD Fam x u θ = (Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ)) := by
  have hcθ : berC θ = θ := by
    unfold berC; rw [min_eq_right hθ.2.le]; exact max_eq_right hθ.1.le
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u] fun v => berK v θ := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [ber_rateI Fam hFam, hcθ, ber_sup_eq θ v hθ hv, EReal.toReal_coe]
  unfold rateD
  rw [hloc.deriv_eq]
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hd : HasDerivAt (fun v => berK v θ)
      ((1 * (Real.log u - Real.log θ) + u * u⁻¹) +
        ((-1) * (Real.log (1 - u) - Real.log (1 - θ)) + (1 - u) * ((-1) / (1 - u)))) u := by
    unfold berK
    have a1 : HasDerivAt (fun v => Real.log v - Real.log θ) (u⁻¹) u :=
      (Real.hasDerivAt_log hu.1.ne').sub_const _
    have a2 : HasDerivAt (fun v => Real.log (1 - v) - Real.log (1 - θ)) ((-1) / (1 - u)) u := by
      have := ((hasDerivAt_id' u).const_sub 1).log hu1.ne'
      simpa [div_eq_mul_inv] using this.sub_const (Real.log (1 - θ))
    have b1 := (hasDerivAt_id' u).mul a1
    have b2 := ((hasDerivAt_id' u).const_sub 1).mul a2
    exact b1.add b2
  rw [hd.deriv]
  have q1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu.1.ne'
  have q2 : (1 - u) * ((-1) / (1 - u)) = -1 := by field_simp
  rw [q1, q2]
  ring

end BOLDSelect.Balance

open ProbabilityTheory
open scoped NNReal

namespace BOLDSelect.Balance



lemma lc_logit_lower (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    4 * |u - v| ≤ |Real.log (u / (1 - u)) - Real.log (v / (1 - v))| := by
  have key : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      4 * (b - a) ≤ Real.log (b / (1 - b)) - Real.log (a / (1 - a)) := by
    intro a b ha hab hb1
    set f : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t) with hf
    have hcont : ContinuousOn f (Icc a b) := by
      apply ContinuousOn.sub
      · exact Real.continuousOn_log.mono (fun t ht => by simp; linarith [ht.1])
      · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          (fun t ht => by simp; linarith [ht.2])).mono (fun t ht => ht)
    have hder : ∀ t ∈ Ioo a b, HasDerivAt f (1 / t + 1 / (1 - t)) t := by
      intro t ht
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by linarith [ht.1])
      have h2 : HasDerivAt (fun s => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log (by linarith [ht.2])).comp t ((hasDerivAt_id t).const_sub 1)
      have := h1.sub h2
      rw [show (1 / t + 1 / (1 - t)) = t⁻¹ - (1 - t)⁻¹ * -1 by ring]
      exact this
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f (fun t => 1 / t + 1 / (1 - t)) hab hcont
      hder
    have hc0 : 0 < c := by linarith [hc.1]
    have hc1 : c < 1 := by linarith [hc.2]
    have hge : 4 ≤ 1 / c + 1 / (1 - c) := by
      rw [div_add_div _ _ hc0.ne' (by linarith), le_div_iff₀ (by nlinarith)]
      nlinarith [sq_nonneg (2 * c - 1)]
    have hfab : f b - f a = (1 / c + 1 / (1 - c)) * (b - a) := by
      rw [hcd]; field_simp [show b - a ≠ 0 by linarith]
    have e : Real.log (b / (1 - b)) - Real.log (a / (1 - a)) = f b - f a := by
      simp only [hf]
      rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    rw [e, hfab]
    exact mul_le_mul_of_nonneg_right hge (by linarith)
  rcases lt_trichotomy u v with h | h | h
  · have := key u v hu.1 h hv.2
    rw [abs_sub_comm u v, abs_of_pos (by linarith : 0 < v - u)]
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  · subst h; simp
  · have := key v u hv.1 h hu.2
    rw [abs_of_pos (by linarith : 0 < u - v)]
    exact this.trans (le_abs_self _)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ (A B : ℕ) (u : ℝ), u ∈ uIcc (θ n x) (θ n y) →
      (A : ℝ) * rateD Fam x u (θ n x) + (B : ℝ) * rateD Fam y u (θ n y) = 0 →
      L * A ≤ B → 0 < B → |u - θ n y| ≤ ε := by
  have hF : ∀ z θ, Fam z θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := fun z θ => hFam z θ
  set lg : ℝ → ℝ := fun p => Real.log (p / (1 - p)) with hlg
  set D : ℝ := |lg μx - lg μy| + 1 with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨D / (4 * ε), by positivity, ?_⟩
  have hc : ∀ μ : ℝ, 0 < μ ∧ μ < 1 → ContinuousAt lg μ := fun μ hμ =>
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith [hμ.2])).log
      (div_ne_zero hμ.1.ne' (show (1 : ℝ) - μ ≠ 0 by linarith [hμ.2]))
  have hlog : Tendsto (fun n => lg (θ n x) - lg (θ n y)) atTop (𝓝 (lg μx - lg μy)) :=
    ((hc μx hμx).tendsto.comp hθx).sub ((hc μy hμy).tendsto.comp hθy)
  have e1 : ∀ᶠ n in atTop, θ n x ∈ Ioo 0 1 := hθx (Ioo_mem_nhds hμx.1 hμx.2)
  have e2 : ∀ᶠ n in atTop, θ n y ∈ Ioo 0 1 := hθy (Ioo_mem_nhds hμy.1 hμy.2)
  have e3 : ∀ᶠ n in atTop, lg (θ n x) - lg (θ n y) ∈
      Ioo (lg μx - lg μy - 1) (lg μx - lg μy + 1) :=
    hlog (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [e1, e2, e3] with n h1 h2 h3 A B u hu heq hL hB
  have hu01 : 0 < u ∧ u < 1 := by
    rcases le_total (θ n x) (θ n y) with hle | hle
    · rw [uIcc_of_le hle] at hu
      exact ⟨by linarith [hu.1, h1.1], by linarith [hu.2, h2.2]⟩
    · rw [uIcc_of_ge hle] at hu
      exact ⟨by linarith [hu.1, h2.1], by linarith [hu.2, h1.2]⟩
  have hdx : |lg (θ n x) - lg (θ n y)| ≤ D := by
    rw [hD]
    have := abs_sub_abs_le_abs_sub (lg (θ n x) - lg (θ n y)) (lg μx - lg μy)
    have h4 : |lg (θ n x) - lg (θ n y) - (lg μx - lg μy)| < 1 :=
      abs_lt.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    linarith
  have hlgeq : ∀ p : ℝ, 0 < p ∧ p < 1 → lg p = Real.log p - Real.log (1 - p) := fun p hp => by
    rw [hlg]; dsimp only; rw [Real.log_div hp.1.ne' (by linarith [hp.2])]
  rw [ber_rateD Fam hF x u _ hu01 ⟨h1.1, h1.2⟩, ber_rateD Fam hF y u _ hu01 ⟨h2.1, h2.2⟩] at heq
  have hxl := hlgeq _ ⟨h1.1, h1.2⟩
  have hyl := hlgeq _ ⟨h2.1, h2.2⟩
  have hul := hlgeq _ hu01
  set a := |lg u - lg (θ n y)| with ha
  set d := |lg (θ n x) - lg (θ n y)| with hd
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hkey : ((A : ℝ) + B) * a = A * d := by
    have e : ((A : ℝ) + B) * (lg u - lg (θ n y)) = A * (lg (θ n x) - lg (θ n y)) := by
      rw [hxl, hyl, hul]; linarith
    have := congrArg abs e
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A + B), abs_of_nonneg hA0] at this
    exact this
  have ha0 : 0 ≤ a := abs_nonneg _
  have hstep : (D / (4 * ε)) * a ≤ D := by
    rcases hA0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_add] at hkey
      have : a = 0 := by
        rcases mul_eq_zero.mp hkey with h | h
        · linarith
        · exact h
      rw [this, mul_zero]; linarith
    · have h5 : (D / (4 * ε)) * A ≤ B := hL
      have h6 : (D / (4 * ε)) * A * a ≤ B * a := mul_le_mul_of_nonneg_right h5 ha0
      have h7 : A * a + B * a = A * d := by linarith
      have h8 : A * ((D / (4 * ε)) * a) ≤ A * D := by
        have : A * d ≤ A * D := mul_le_mul_of_nonneg_left hdx hA0
        nlinarith
      exact le_of_mul_le_mul_left h8 h0
  have hCa : a ≤ 4 * ε := by
    have h9 : a * D ≤ 4 * ε * D := by
      have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 4 * ε)
      rw [show 4 * ε * (D / (4 * ε) * a) = a * D by field_simp] at this
      linarith
    exact le_of_mul_le_mul_right h9 hD0
  have h4 := lc_logit_lower u (θ n y) hu01 ⟨h2.1, h2.2⟩
  have : 4 * |u - θ n y| ≤ a := h4
  linarith


