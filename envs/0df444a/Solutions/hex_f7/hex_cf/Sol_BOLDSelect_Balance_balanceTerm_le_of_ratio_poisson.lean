-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_le_of_ratio_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:06:07.668123+00:00
-- url     : https://prove2.me/submissions/1ff821b8-8029-451a-8d76-7fc8cf36ef9e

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

lemma bu_ne2 (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1) (hq : 0 < t.2.2) (hpq : t.2.1 ≠ t.2.2)
    (hl : t.1 < 1) : Real.exp (bu_w t) ≠ t.2.2 := by
  intro h
  have h1 : bu_w t = Real.log t.2.2 := by rw [← h, Real.log_exp]
  unfold bu_w at h1
  have : (1 - t.1) * (Real.log t.2.1 - Real.log t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · exact hpq (Real.log_injOn_pos hp hq (by linarith))

lemma bu_cont2 (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1) (hq : 0 < t.2.2) (hpq : t.2.1 ≠ t.2.2)
    (hl : t.1 < 1) : ContinuousAt bu_F t := by
  have hp0 : t.2.1 ≠ 0 := hp.ne'
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hp' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hw : ContinuousAt bu_w t :=
    ((continuousAt_const.sub hf).mul (hp'.log hp0)).add (hf.mul (hq'.log hq0))
  have hU : ContinuousAt (fun s => Real.exp (bu_w s)) t := hw.rexp
  have hUp : Real.exp (bu_w t) / t.2.1 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hp0
  have hUq : Real.exp (bu_w t) / t.2.2 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hq0
  have h1 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.1) t :=
    ((hU.mul ((hU.div hp' hp0).log hUp)).sub hU).add hp'
  have h2 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.2) t :=
    ((hU.mul ((hU.div hq' hq0).log hUq)).sub hU).add hq'
  have hden : bu_psi (Real.exp (bu_w t)) t.2.2 ≠ 0 :=
    (bu_psi_pos _ _ (Real.exp_pos _) hq (bu_ne2 t hp hq hpq hl)).ne'
  exact h1.div h2 hden

lemma bu_F_zero (p q : ℝ) (hp : 0 < p) : bu_F (0, p, q) = 0 := by
  unfold bu_F bu_w bu_psi
  simp only [sub_zero, one_mul, zero_mul, add_zero, Real.exp_log hp, div_self hp.ne',
    Real.log_one, mul_zero, zero_sub, neg_add_cancel, zero_div]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx)
    (hμy : 0 < μy) (hne : μx ≠ μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) (η : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L * N n y ≤ N n x → 0 < N n x →
      rateE Fam x (root Fam (N n) (θ n) x y) (θ n x) /
        rateE Fam y (root Fam (N n) (θ n) x y) (θ n y) ≤ ENNReal.ofReal η := by
  have hd : 0 < |μx - μy| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set r : ℝ := min (min μx μy) |μx - μy| / 3 with hr
  have hm : 0 < min (min μx μy) |μx - μy| := lt_min (lt_min hμx hμy) hd
  have hr0 : 0 < r := by rw [hr]; exact div_pos hm (by norm_num)
  have hm1 : min (min μx μy) |μx - μy| ≤ μx := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : min (min μx μy) |μx - μy| ≤ μy := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : min (min μx μy) |μx - μy| ≤ |μx - μy| := min_le_right _ _
  set B : Set (ℝ × ℝ) := Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r) with hB
  have hBp : ∀ s ∈ B, 0 < s.1 ∧ 0 < s.2 ∧ s.1 ≠ s.2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hs
    refine ⟨by rw [hr] at h1; linarith [h1.1], by rw [hr] at h2; linarith [h2.1], fun he => ?_⟩
    have : |μx - μy| ≤ 2 * r := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [hr] at this; linarith
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 (1 / 2) ×ˢ B with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hFc : ContinuousOn bu_F K := fun t ht =>
    (bu_cont2 t (hBp t.2 ht.2).1 (hBp t.2 ht.2).2.1 (hBp t.2 ht.2).2.2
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
  have hpx : 0 < θ n x := (hBp (θ n x, θ n y) ⟨h1, h2⟩).1
  have hpy : 0 < θ n y := (hBp (θ n x, θ n y) ⟨h1, h2⟩).2.1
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
  have hlam' : C / (A + C) < δ' := by rw [div_lt_iff₀ hAC]; linarith
  set t : ℝ × ℝ × ℝ := (C / (A + C), θ n x, θ n y) with ht
  have htK : t ∈ K := by
    refine ⟨⟨div_nonneg hC0 hAC.le, by linarith [min_le_right δ (1 / 2 : ℝ)]⟩, h1, h2⟩
  have h0K : ((0 : ℝ), θ n x, θ n y) ∈ K := ⟨⟨le_rfl, by norm_num⟩, h1, h2⟩
  have hdist : dist t ((0 : ℝ), θ n x, θ n y) < δ := by
    rw [ht, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self,
      max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0 hAC.le)]
    linarith [min_le_left δ (1 / 2 : ℝ)]
  have hF := hδK _ htK _ h0K hdist
  rw [Real.dist_eq, bu_F_zero _ _ hpx, sub_zero] at hF
  have hN : 0 < N n x + N n y := by omega
  have hroot := (gammaRate_poisson Fam hFam (N n) (θ n) x y hpx hpy hN _ rfl).1
  have hw : ((N n x : ℝ) * Real.log (θ n x) + (N n y : ℝ) * Real.log (θ n y)) /
      ((N n x : ℝ) + (N n y : ℝ)) = bu_w t := by
    rw [ht]; unfold bu_w; dsimp only; rw [← hA, ← hC]; field_simp; ring
  rw [hw] at hroot
  have hl1 : t.1 < 1 := by rw [ht]; dsimp only; linarith [min_le_right δ (1 / 2 : ℝ)]
  have hden : 0 < bu_psi (Real.exp (bu_w t)) (θ n y) :=
    bu_psi_pos _ _ (Real.exp_pos _) hpy (bu_ne2 t hpx hpy hpne hl1)
  have r1 : rateE Fam x (Real.exp (bu_w t)) (θ n x) = ENNReal.ofReal (bu_psi (Real.exp (bu_w t)) (θ n x)) :=
    bu_rate Fam hFam x _ _ hpx (Real.exp_pos _)
  have r2 : rateE Fam y (Real.exp (bu_w t)) (θ n y) = ENNReal.ofReal (bu_psi (Real.exp (bu_w t)) (θ n y)) :=
    bu_rate Fam hFam y _ _ hpy (Real.exp_pos _)
  rw [hroot, r1, r2, ← ENNReal.ofReal_div_of_pos hden]
  apply ENNReal.ofReal_le_ofReal
  have e : bu_F t = bu_psi (Real.exp (bu_w t)) (θ n x) / bu_psi (Real.exp (bu_w t)) (θ n y) := rfl
  have := (abs_lt.mp hF).2
  rw [e] at this
  exact this.le


