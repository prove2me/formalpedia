-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_strict_gap_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:23.451647+00:00
-- url     : https://prove2.me/submissions/432c2890-08d6-408a-968b-02ece05530eb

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

lemma bu_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bu_psi_up (θ a b : ℝ) (hθ : 0 < θ) (ha : θ ≤ a) (hab : a < b) :
    bu_psi a θ < bu_psi b θ := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 := bu_part_lt b a hb0 ha0 hab.ne'
  unfold bu_psi
  rw [Real.log_div hb0.ne' hθ.ne', Real.log_div ha0.ne' hθ.ne']
  rw [Real.log_div ha0.ne' hb0.ne'] at h1
  have h2 : Real.log θ ≤ Real.log a := Real.log_le_log hθ ha
  have h3 : 0 ≤ (b - a) * (Real.log a - Real.log θ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bu_psi_down (θ a b : ℝ) (ha0 : 0 < a) (hab : a < b) (hb : b ≤ θ) :
    bu_psi b θ < bu_psi a θ := by
  have hb0 : 0 < b := by linarith
  have hθ : 0 < θ := by linarith
  have h1 := bu_part_lt a b ha0 hb0 hab.ne
  unfold bu_psi
  rw [Real.log_div hb0.ne' hθ.ne', Real.log_div ha0.ne' hθ.ne']
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 : Real.log b ≤ Real.log θ := Real.log_le_log hb0 hb
  have h3 : 0 ≤ (b - a) * (Real.log θ - Real.log b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bu_F_nonneg (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hp : 0 < t.2.1) : 0 ≤ bu_F t :=
  div_nonneg (bu_psi_nonneg _ _ (Real.exp_pos _) hp) (bu_psi_nonneg _ _ (Real.exp_pos _) hq)

lemma bu_mono (l l' p q : ℝ) (hl : 0 ≤ l) (hll : l < l') (hl' : l' < 1) (hq : 0 < q)
    (hqp : q < p) : bu_F (l, p, q) < bu_F (l', p, q) := by
  have hlog : Real.log q < Real.log p := Real.log_lt_log hq hqp
  have hw : bu_w (l', p, q) < bu_w (l, p, q) := by
    unfold bu_w; dsimp only; nlinarith
  have hwp : bu_w (l, p, q) ≤ Real.log p := by unfold bu_w; dsimp only; nlinarith
  have hwq : Real.log q ≤ bu_w (l', p, q) := by unfold bu_w; dsimp only; nlinarith
  set U := Real.exp (bu_w (l, p, q)) with hU
  set U' := Real.exp (bu_w (l', p, q)) with hU'
  have hUU : U' < U := Real.exp_lt_exp.mpr hw
  have hUp : U ≤ p := by
    have := Real.exp_le_exp.mpr hwp; rwa [Real.exp_log (by linarith : 0 < p)] at this
  have hUq : q ≤ U' := by
    have := Real.exp_le_exp.mpr hwq; rwa [Real.exp_log hq] at this
  have hne' : U' ≠ q := bu_ne (l', p, q) hq hqp hl'
  have hne : U ≠ q := bu_ne (l, p, q) hq hqp (by linarith)
  have hd' : 0 < bu_psi U' q := bu_psi_pos _ _ (Real.exp_pos _) hq hne'
  have hd : 0 < bu_psi U q := bu_psi_pos _ _ (Real.exp_pos _) hq hne
  have hn : 0 ≤ bu_psi U p := bu_psi_nonneg _ _ (Real.exp_pos _) (by linarith)
  have h1 : bu_psi U p < bu_psi U' p := bu_psi_down p U' U (Real.exp_pos _) hUU hUp
  have h2 : bu_psi U' q < bu_psi U q := bu_psi_up q U' U hq hUq hUU
  show bu_psi U p / bu_psi U q < bu_psi U' p / bu_psi U' q
  rw [div_lt_div_iff₀ hd hd']
  calc bu_psi U p * bu_psi U' q ≤ bu_psi U p * bu_psi U q :=
        mul_le_mul_of_nonneg_left h2.le hn
    _ < bu_psi U' p * bu_psi U q := mul_lt_mul_of_pos_right h1 hd

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (l0 l1 : ℝ) (hl0 : 0 < l0)
    (hl1 : l1 < 1) :
    ∃ r > 0, ∀ δ > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ : Fin M → ℝ),
      θ x ∈ Icc (μx - r) (μx + r) → θ y ∈ Icc (μy - r) (μy + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      (N y : ℝ) / (N x + N y) + δ ≤ (N' y : ℝ) / (N' x + N' y) →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) +
          ENNReal.ofReal η ≤
        rateE Fam x (root Fam N' θ x y) (θ x) / rateE Fam y (root Fam N' θ x y) (θ y) := by
  set r : ℝ := min μy (μx - μy) / 3 with hr
  have hr0 : 0 < r := by rw [hr]; exact div_pos (lt_min hμy (by linarith)) (by norm_num)
  have hr1 : r < μy := by
    rw [hr]; have := min_le_left μy (μx - μy); linarith
  have hr2 : 2 * r < μx - μy := by
    rw [hr]; have := min_le_right μy (μx - μy); have := lt_min hμy (sub_pos.mpr hxy); linarith
  refine ⟨r, hr0, fun δ hδ => ?_⟩
  set B : Set (ℝ × ℝ) := Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r) with hB
  set S : Set (ℝ × ℝ × ℝ × ℝ) := (Icc l0 l1 ×ˢ (Icc l0 l1 ×ˢ B)) ∩ {s | s.1 + δ ≤ s.2.1} with hS
  have hSc : IsCompact S := by
    apply IsCompact.inter_right (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))
    exact isClosed_le (continuous_fst.add continuous_const) (continuous_fst.comp continuous_snd)
  have hSp : ∀ s ∈ S, 0 < s.2.2.2 ∧ s.2.2.2 < s.2.2.1 ∧ 0 < s.1 ∧ s.1 + δ ≤ s.2.1 ∧ s.2.1 < 1 := by
    intro s hs
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hs
    exact ⟨by linarith [h4.1], by linarith [h4.2, h3.1], by linarith [h1.1], h5, by linarith [h2.2]⟩
  set H : ℝ × ℝ × ℝ × ℝ → ℝ := fun s => bu_F s.2 - bu_F (s.1, s.2.2) with hH
  have hHc : ContinuousOn H S := by
    intro s hs
    obtain ⟨a1, a2, a3, a4, a5⟩ := hSp s hs
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    · exact ContinuousAt.comp (f := fun s : ℝ × ℝ × ℝ × ℝ => s.2)
        (bu_cont s.2 a1 a2 a5) continuous_snd.continuousAt
    · exact ContinuousAt.comp (f := fun s : ℝ × ℝ × ℝ × ℝ => (s.1, s.2.2))
        (bu_cont (s.1, s.2.2) a1 a2 (by dsimp only; linarith))
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hHpos : ∀ s ∈ S, 0 < H s := by
    intro s hs
    obtain ⟨a1, a2, a3, a4, a5⟩ := hSp s hs
    have := bu_mono s.1 s.2.1 s.2.2.1 s.2.2.2 a3.le (by linarith) a5 a1 a2
    simp only [hH]
    linarith
  obtain ⟨η, hη, hηS⟩ : ∃ η > 0, ∀ s ∈ S, η ≤ H s := by
    by_cases hne : S.Nonempty
    · obtain ⟨s0, hs0, hmin⟩ := hSc.exists_isMinOn hne hHc
      exact ⟨H s0, hHpos s0 hs0, fun s hs => hmin hs⟩
    · refine ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
  refine ⟨η, hη, fun N N' θ h1 h2 h5 h6 h7 => ?_⟩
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
  have hyx : θ y < θ x := by linarith [h2.2, h1.1]
  rw [bu_val Fam hFam N θ x y hθx hθy hyx a1 a2, bu_val Fam hFam N' θ x y hθx hθy hyx b1 b2]
  have hs : ((N y : ℝ) / (N x + N y), (N' y : ℝ) / (N' x + N' y), θ x, θ y) ∈ S :=
    ⟨⟨h5, h6, h1, h2⟩, h7⟩
  have hle := hηS _ hs
  simp only [hH] at hle
  have h0 := bu_F_nonneg ((N y : ℝ) / (N x + N y), θ x, θ y) hθy hθx
  rw [← ENNReal.ofReal_add h0 hη.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)


