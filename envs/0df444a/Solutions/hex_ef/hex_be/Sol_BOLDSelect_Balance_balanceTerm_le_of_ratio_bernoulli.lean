-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_le_of_ratio_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:07:23.821244+00:00
-- url     : https://prove2.me/submissions/dfd11197-7e13-458f-9366-27981cc934e0

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

/-- clamped success probability -/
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



lemma ber_logit_ge (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) (h : θ < u) :
    2 * (u - θ) ≤ (Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ)) := by
  have h1 : 1 - θ / u ≤ Real.log u - Real.log θ := by
    have := Real.log_le_sub_one_of_pos (div_pos hθ.1 hu.1)
    rw [Real.log_div hθ.1.ne' hu.1.ne'] at this; linarith
  have h2 : 1 - (1 - u) / (1 - θ) ≤ Real.log (1 - θ) - Real.log (1 - u) := by
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith [hu.2] : (0:ℝ) < 1 - u)
      (by linarith [hθ.2] : (0:ℝ) < 1 - θ))
    rw [Real.log_div (by linarith [hu.2]) (by linarith [hθ.2])] at this; linarith
  have e1 : 1 - θ / u = (u - θ) / u := by rw [sub_div, div_self hu.1.ne']
  have e2 : 1 - (1 - u) / (1 - θ) = (u - θ) / (1 - θ) := by
    have : (1 - θ) ≠ 0 := by linarith [hθ.2]
    field_simp; ring
  have f1 : u - θ ≤ (u - θ) / u := by
    rw [le_div_iff₀ hu.1]; nlinarith [hu.2]
  have f2 : u - θ ≤ (u - θ) / (1 - θ) := by
    rw [le_div_iff₀ (by linarith [hθ.2])]; nlinarith [hθ.1]
  linarith


noncomputable def berL (p : ℝ) : ℝ := Real.log p - Real.log (1 - p)

lemma berL_strictMonoOn : StrictMonoOn berL (Ioo 0 1) := by
  intro θ hθ u hu h
  have := ber_logit_ge u θ hu hθ h
  unfold berL; linarith



lemma bv_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bv_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part v t hv.1 ht.1
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part_lt v t hv.1 ht.1 hne
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma bv_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _

noncomputable def bv_lg (p : ℝ) : ℝ := Real.log p - Real.log (1 - p)

noncomputable def bv_w (t : ℝ × ℝ × ℝ) : ℝ := (1 - t.1) * bv_lg t.2.1 + t.1 * bv_lg t.2.2

noncomputable def bv_U (t : ℝ × ℝ × ℝ) : ℝ := 1 / (1 + Real.exp (-(bv_w t)))

noncomputable def bv_K (v θ : ℝ) : ℝ := v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))

noncomputable def bv_F (t : ℝ × ℝ × ℝ) : ℝ := bv_K (bv_U t) t.2.1 / bv_K (bv_U t) t.2.2

lemma bv_U_mem (t : ℝ × ℝ × ℝ) : (0 < bv_U t ∧ bv_U t < 1) ∧ Real.log (bv_U t / (1 - bv_U t)) = bv_w t :=
  bv_logit (bv_w t) (bv_U t) (by unfold bv_U; rw [one_div])

lemma bv_lg_eq (p : ℝ) (hp : 0 < p ∧ p < 1) : Real.log (p / (1 - p)) = bv_lg p := by
  unfold bv_lg; rw [Real.log_div hp.1.ne' (by linarith [hp.2])]

lemma bv_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

lemma bv_ne2 (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1 ∧ t.2.1 < 1) (hq : 0 < t.2.2 ∧ t.2.2 < 1)
    (hpq : t.2.1 ≠ t.2.2) (hl : t.1 < 1) : bv_U t ≠ t.2.2 := by
  intro h
  have h1 := (bv_U_mem t).2
  rw [h, bv_lg_eq _ hq] at h1
  unfold bv_w at h1
  have : (1 - t.1) * (bv_lg t.2.1 - bv_lg t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · apply hpq
    exact berL_strictMonoOn.injOn ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩ (by unfold berL; unfold bv_lg at h2; linarith)

lemma bv_U_zero (p q : ℝ) (hp : 0 < p ∧ p < 1) : bv_U (0, p, q) = p := by
  obtain ⟨hU, hUl⟩ := bv_U_mem (0, p, q)
  have hw : bv_w (0, p, q) = bv_lg p := by unfold bv_w; dsimp only; ring
  rw [hw, ← bv_lg_eq p hp] at hUl
  have := berL_strictMonoOn.injOn ⟨hU.1, hU.2⟩ ⟨hp.1, hp.2⟩ (by
    unfold berL; rw [← Real.log_div hU.1.ne' (by linarith [hU.2]),
      ← Real.log_div hp.1.ne' (by linarith [hp.2])]; exact hUl)
  exact this

lemma bv_F_zero (p q : ℝ) (hp : 0 < p ∧ p < 1) : bv_F (0, p, q) = 0 := by
  unfold bv_F
  rw [bv_U_zero p q hp]
  have : bv_K p p = 0 := by
    unfold bv_K; rw [div_self hp.1.ne', div_self (by linarith [hp.2] : (1 : ℝ) - p ≠ 0), Real.log_one]; ring
  rw [this, zero_div]

lemma bv_cont2 (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1 ∧ t.2.1 < 1) (hq0' : 0 < t.2.2 ∧ t.2.2 < 1)
    (hpq : t.2.1 ≠ t.2.2) (hl : t.1 < 1) : ContinuousAt bv_F t := by
  have hq : 0 < t.2.2 := hq0'.1
  have hp1 : t.2.1 < 1 := hp.2
  have hp0 : t.2.1 ≠ 0 := hp.1.ne'
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hp10 : 1 - t.2.1 ≠ 0 := by linarith
  have hq10 : 1 - t.2.2 ≠ 0 := by linarith [hq0'.2]
  have hp' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hlp : ContinuousAt (fun s : ℝ × ℝ × ℝ => bv_lg s.2.1) t :=
    (hp'.log hp0).sub ((continuousAt_const.sub hp').log hp10)
  have hlq : ContinuousAt (fun s : ℝ × ℝ × ℝ => bv_lg s.2.2) t :=
    (hq'.log hq0).sub ((continuousAt_const.sub hq').log hq10)
  have hw : ContinuousAt bv_w t := ((continuousAt_const.sub hf).mul hlp).add (hf.mul hlq)
  have hden : 1 + Real.exp (-(bv_w t)) ≠ 0 := by positivity
  have hU : ContinuousAt bv_U t := continuousAt_const.div (continuousAt_const.add hw.neg.rexp) hden
  obtain ⟨⟨hU0, hU1⟩, -⟩ := bv_U_mem t
  have hK : ∀ (g : ℝ × ℝ × ℝ → ℝ), ContinuousAt g t → 0 < g t → g t < 1 →
      ContinuousAt (fun s => bv_K (bv_U s) (g s)) t := by
    intro g hg hg0 hg1
    exact (hU.mul ((hU.div hg hg0.ne').log (div_ne_zero hU0.ne' hg0.ne'))).add
      ((continuousAt_const.sub hU).mul (((continuousAt_const.sub hU).div
        (continuousAt_const.sub hg) (show (1 : ℝ) - g t ≠ 0 by linarith)).log
        (div_ne_zero (show (1 : ℝ) - bv_U t ≠ 0 by linarith) (show (1 : ℝ) - g t ≠ 0 by linarith))))
  have hd : bv_K (bv_U t) t.2.2 ≠ 0 :=
    (bv_K_pos _ _ ⟨hU0, hU1⟩ hq0' (bv_ne2 t hp hq0' hpq hl)).ne'
  exact (hK _ hp' hp.1 hp1).div (hK _ hq' hq hq0'.2) hd

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1) (hne : μx ≠ μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) (η : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L * N n y ≤ N n x → 0 < N n x →
      rateE Fam x (root Fam (N n) (θ n) x y) (θ n x) /
        rateE Fam y (root Fam (N n) (θ n) x y) (θ n y) ≤ ENNReal.ofReal η := by
  have hd : 0 < |μx - μy| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set c : ℝ := min (min (min μx μy) (min (1 - μx) (1 - μy))) |μx - μy| with hc
  have hc0 : 0 < c := lt_min (lt_min (lt_min hμx.1 hμy.1)
    (lt_min (by linarith [hμx.2]) (by linarith [hμy.2]))) hd
  have hc1 : c ≤ μx := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ μy := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ 1 - μx := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c ≤ 1 - μy := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc5 : c ≤ |μx - μy| := min_le_right _ _
  set r : ℝ := c / 3 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set B : Set (ℝ × ℝ) := Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r) with hB
  have hBp : ∀ s ∈ B, (0 < s.1 ∧ s.1 < 1) ∧ (0 < s.2 ∧ s.2 < 1) ∧ s.1 ≠ s.2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hs
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      fun he => ?_⟩
    have : |μx - μy| ≤ 2 * r := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 (1 / 2) ×ˢ B with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hFc : ContinuousOn bv_F K := fun t ht =>
    (bv_cont2 t (hBp t.2 ht.2).1 (hBp t.2 ht.2).2.1 (hBp t.2 ht.2).2.2
      (by linarith [ht.1.2])).continuousWithinAt
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hFc) η hη
  set δ' : ℝ := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  refine ⟨1 / δ', by positivity, ?_⟩
  have hev1 : ∀ᶠ n in atTop, θ n x ∈ Icc (μx - r) (μx + r) :=
    hθx (Icc_mem_nhds (by linarith) (by linarith))
  have hev2 : ∀ᶠ n in atTop, θ n y ∈ Icc (μy - r) (μy + r) :=
    hθy (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev1, hev2] with n h1 h2 hL hx
  have hpx : 0 < θ n x ∧ θ n x < 1 := (hBp (θ n x, θ n y) ⟨h1, h2⟩).1
  have hpy : 0 < θ n y ∧ θ n y < 1 := (hBp (θ n x, θ n y) ⟨h1, h2⟩).2.1
  have hpne : θ n x ≠ θ n y := (hBp (θ n x, θ n y) ⟨h1, h2⟩).2.2
  set A : ℝ := (N n x : ℝ) with hA
  set C : ℝ := (N n y : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast hx
  have hAC : 0 < A + C := by linarith
  have hlam : C < δ' * (A + C) := by
    have h3 : C ≤ δ' * A := by
      have := mul_le_mul_of_nonneg_left hL hδ'0.le
      rw [← mul_assoc, mul_one_div_cancel hδ'0.ne', one_mul] at this; exact this
    rcases hC0.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [add_zero]; exact mul_pos hδ'0 hA0
    · nlinarith [mul_pos hδ'0 h0]
  set t : ℝ × ℝ × ℝ := (C / (A + C), θ n x, θ n y) with ht
  have htK : t ∈ K := by
    refine ⟨⟨div_nonneg hC0 hAC.le, ?_⟩, h1, h2⟩
    have : C / (A + C) < δ' := by rw [div_lt_iff₀ hAC]; linarith
    linarith [min_le_right δ (1 / 2 : ℝ)]
  have h0K : ((0 : ℝ), θ n x, θ n y) ∈ K := ⟨⟨le_rfl, by norm_num⟩, h1, h2⟩
  have hdist : dist t ((0 : ℝ), θ n x, θ n y) < δ := by
    rw [ht, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self,
      max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0 hAC.le)]
    have : C / (A + C) < δ' := by rw [div_lt_iff₀ hAC]; linarith
    linarith [min_le_left δ (1 / 2 : ℝ)]
  have hF := hδK _ htK _ h0K hdist
  rw [Real.dist_eq, bv_F_zero _ _ hpx, sub_zero] at hF
  have hl1 : t.1 < 1 := by
    rw [ht]; dsimp only
    have : C / (A + C) < δ' := by rw [div_lt_iff₀ hAC]; linarith
    linarith [min_le_right δ (1 / 2 : ℝ)]
  -- the root
  have hroot : root Fam (N n) (θ n) x y = bv_U t := by
    rcases Nat.eq_zero_or_pos (N n y) with h0 | h0
    · have hU1 : bv_U t = θ n x := by
        have : t = (0, θ n x, θ n y) := by
          rw [ht]; congr 1; rw [hC, h0, Nat.cast_zero, zero_div]
        rw [this]; exact bv_U_zero _ _ hpx
      rw [hU1]
      have hF' : ∀ z θ, Fam z θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := fun z θ => hFam z θ
      have hy0 : (N n y : ℝ) = 0 := by rw [h0, Nat.cast_zero]
      have hex : ∃ u ∈ uIcc (θ n x) (θ n y),
          (N n x : ℝ) * rateD Fam x u (θ n x) + (N n y : ℝ) * rateD Fam y u (θ n y) = 0 := by
        refine ⟨θ n x, left_mem_uIcc, ?_⟩
        rw [hy0, ber_rateD Fam hF' x _ _ hpx hpx]; ring
      unfold root
      rw [dif_pos hex]
      obtain ⟨hmem, heq⟩ := hex.choose_spec
      set u := hex.choose with hu
      have hu01 : 0 < u ∧ u < 1 := by
        rcases le_total (θ n x) (θ n y) with hle | hle
        · rw [uIcc_of_le hle] at hmem; exact ⟨by linarith [hmem.1, hpx.1], by linarith [hmem.2, hpy.2]⟩
        · rw [uIcc_of_ge hle] at hmem; exact ⟨by linarith [hmem.1, hpy.1], by linarith [hmem.2, hpx.2]⟩
      rw [hy0, zero_mul, add_zero, ber_rateD Fam hF' x _ _ hu01 hpx] at heq
      have hx0 : (N n x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      have hL' : berL u = berL (θ n x) := by
        have := (mul_eq_zero.mp heq).resolve_left hx0
        unfold berL; linarith
      exact berL_strictMonoOn.injOn ⟨hu01.1, hu01.2⟩ ⟨hpx.1, hpx.2⟩ hL'
    · have hr := root_bernoulli Fam hFam (N n) (θ n) x y hx h0 hpx hpy
      have hw : ((N n x : ℝ) * (Real.log (θ n x) - Real.log (1 - θ n x)) +
          (N n y : ℝ) * (Real.log (θ n y) - Real.log (1 - θ n y))) /
          ((N n x : ℝ) + (N n y : ℝ)) = bv_w t := by
        rw [ht]; unfold bv_w bv_lg; dsimp only; rw [← hA, ← hC]; field_simp; ring
      rw [hr, hw]; rfl
  obtain ⟨hU, -⟩ := bv_U_mem t
  have hden : 0 < bv_K (bv_U t) (θ n y) := bv_K_pos _ _ hU hpy (bv_ne2 t hpx hpy hpne hl1)
  have r1 : rateE Fam x (bv_U t) (θ n x) = ENNReal.ofReal (bv_K (bv_U t) (θ n x)) :=
    bv_rate Fam hFam x _ _ hU hpx
  have r2 : rateE Fam y (bv_U t) (θ n y) = ENNReal.ofReal (bv_K (bv_U t) (θ n y)) :=
    bv_rate Fam hFam y _ _ hU hpy
  rw [hroot, r1, r2, ← ENNReal.ofReal_div_of_pos hden]
  apply ENNReal.ofReal_le_ofReal
  have e : bv_F t = bv_K (bv_U t) (θ n x) / bv_K (bv_U t) (θ n y) := rfl
  have := (abs_lt.mp hF).2
  rw [e] at this
  exact this.le


