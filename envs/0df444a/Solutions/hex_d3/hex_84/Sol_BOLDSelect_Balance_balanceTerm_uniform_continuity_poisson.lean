-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_uniform_continuity_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:53.0623+00:00
-- url     : https://prove2.me/submissions/ad0edbb9-1b29-442c-9ccd-8c4e46159b81

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bu_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _

/-- the weighted log-mean `w(λ,p,q) = (1-λ) log p + λ log q`. -/
noncomputable def bu_w (t : ℝ × ℝ × ℝ) : ℝ := (1 - t.1) * Real.log t.2.1 + t.1 * Real.log t.2.2

noncomputable def bu_psi (v θ : ℝ) : ℝ := v * Real.log (v / θ) - v + θ

noncomputable def bu_F (t : ℝ × ℝ × ℝ) : ℝ :=
  bu_psi (Real.exp (bu_w t)) t.2.1 / bu_psi (Real.exp (bu_w t)) t.2.2

lemma bu_ne (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hl : t.1 < 1) :
    Real.exp (bu_w t) ≠ t.2.2 := by
  intro h
  have h1 : bu_w t = Real.log t.2.2 := by rw [← h, Real.log_exp]
  have hlog : Real.log t.2.2 < Real.log t.2.1 := Real.log_lt_log hq hqp
  unfold bu_w at h1
  have : (1 - t.1) * (Real.log t.2.1 - Real.log t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · linarith

lemma bu_cont (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hl : t.1 < 1) :
    ContinuousAt bu_F t := by
  have hp0 : t.2.1 ≠ 0 := by linarith
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hp : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hw : ContinuousAt bu_w t :=
    ((continuousAt_const.sub hf).mul (hp.log hp0)).add (hf.mul (hq'.log hq0))
  have hU : ContinuousAt (fun s => Real.exp (bu_w s)) t := hw.rexp
  have hUp : Real.exp (bu_w t) / t.2.1 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hp0
  have hUq : Real.exp (bu_w t) / t.2.2 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hq0
  have h1 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.1) t :=
    ((hU.mul ((hU.div hp hp0).log hUp)).sub hU).add hp
  have h2 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.2) t :=
    ((hU.mul ((hU.div hq' hq0).log hUq)).sub hU).add hq'
  have hden : bu_psi (Real.exp (bu_w t)) t.2.2 ≠ 0 :=
    (bu_psi_pos _ _ (Real.exp_pos _) hq (bu_ne t hq hqp hl)).ne'
  exact h1.div h2 hden

lemma bu_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hyx : θ y < θ x) (hNx : 0 < N x) (hNy : 0 < N y) :
    rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
      ENNReal.ofReal (bu_F ((N y : ℝ) / (N x + N y), θ x, θ y)) := by
  have hAB : (0 : ℝ) < (N x : ℝ) + N y := by positivity
  have hr := (gammaRate_poisson Fam hFam N θ x y hθx hθy (by omega) _ rfl).1
  have hw : ((N x : ℝ) * Real.log (θ x) + (N y : ℝ) * Real.log (θ y)) / ((N x : ℝ) + (N y : ℝ)) =
      bu_w ((N y : ℝ) / (N x + N y), θ x, θ y) := by
    unfold bu_w; field_simp; ring
  rw [hw] at hr
  set t : ℝ × ℝ × ℝ := ((N y : ℝ) / (N x + N y), θ x, θ y) with ht
  have hl : t.1 < 1 := by
    rw [ht]; dsimp only
    rw [div_lt_one hAB]; have : (0 : ℝ) < N x := by exact_mod_cast hNx
    linarith
  have hne := bu_ne t hθy hyx hl
  rw [hr, bu_rate Fam hFam x _ _ hθx (Real.exp_pos _), bu_rate Fam hFam y _ _ hθy (Real.exp_pos _),
    ← ENNReal.ofReal_div_of_pos (bu_psi_pos _ _ (Real.exp_pos _) hθy hne)]
  rfl

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (l0 l1 : ℝ) (hl0 : 0 < l0)
    (hl1 : l1 < 1) :
    ∃ r > 0, ∀ ε > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
      θ x ∈ Icc (μx - r) (μx + r) → θ y ∈ Icc (μy - r) (μy + r) →
      θ' x ∈ Icc (μx - r) (μx + r) → θ' y ∈ Icc (μy - r) (μy + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      |(N y : ℝ) / (N x + N y) - (N' y : ℝ) / (N' x + N' y)| < η →
      |θ x - θ' x| < η → |θ y - θ' y| < η →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) ≤
        rateE Fam x (root Fam N' θ' x y) (θ' x) / rateE Fam y (root Fam N' θ' x y) (θ' y) +
          ENNReal.ofReal ε := by
  set r : ℝ := min μy (μx - μy) / 3 with hr
  have hr0 : 0 < r := by rw [hr]; exact div_pos (lt_min hμy (by linarith)) (by norm_num)
  have hr1 : r < μy := by
    rw [hr]; have := min_le_left μy (μx - μy); linarith
  have hr2 : 2 * r < μx - μy := by
    rw [hr]; have := min_le_right μy (μx - μy); have := lt_min hμy (sub_pos.mpr hxy); linarith
  set K : Set (ℝ × ℝ × ℝ) := Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))
    with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKp : ∀ t ∈ K, 0 < t.2.2 ∧ t.2.2 < t.2.1 ∧ t.1 < 1 := by
    intro t ht
    rw [hK] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    exact ⟨by linarith [h3.1], by linarith [h3.2, h2.1], by linarith [h1.2]⟩
  have hcont : ContinuousOn bu_F K := fun t ht =>
    (bu_cont t (hKp t ht).1 (hKp t ht).2.1 (hKp t ht).2.2).continuousWithinAt
  have huc := Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous hcont)
  refine ⟨r, hr0, fun ε hε => ?_⟩
  obtain ⟨η, hη, hδ⟩ := huc ε hε
  refine ⟨η, hη, fun N N' θ θ' h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  have hpos : ∀ (K : Fin M → ℕ), (K y : ℝ) / (K x + K y) ∈ Icc l0 l1 → 0 < K x ∧ 0 < K y := by
    intro K hK
    have hy : 0 < K y := by
      by_contra h
      have h0 : K y = 0 := by omega
      rw [h0] at hK; simp at hK; linarith [hK.1]
    refine ⟨?_, hy⟩
    by_contra h
    have h0 : K x = 0 := by omega
    have hy' : (K y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [h0, Nat.cast_zero, zero_add, div_self hy'] at hK
    linarith [hK.2]
  obtain ⟨a1, a2⟩ := hpos N h5
  obtain ⟨b1, b2⟩ := hpos N' h6
  have hθx : 0 < θ x := by linarith [h1.1]
  have hθy : 0 < θ y := by linarith [h2.1]
  have hθx' : 0 < θ' x := by linarith [h3.1]
  have hθy' : 0 < θ' y := by linarith [h4.1]
  have hyx : θ y < θ x := by linarith [h2.2, h1.1]
  have hyx' : θ' y < θ' x := by linarith [h4.2, h3.1]
  rw [bu_val Fam hFam N θ x y hθx hθy hyx a1 a2, bu_val Fam hFam N' θ' x y hθx' hθy' hyx' b1 b2]
  have hd := hδ ((N y : ℝ) / (N x + N y), θ x, θ y) ⟨h5, h1, h2⟩
    ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) ⟨h6, h3, h4⟩ (by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h7 (max_lt h8 h9))
  rw [Real.dist_eq, abs_sub_lt_iff] at hd
  calc ENNReal.ofReal (bu_F ((N y : ℝ) / (N x + N y), θ x, θ y))
      ≤ ENNReal.ofReal (bu_F ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := ENNReal.ofReal_add_le


