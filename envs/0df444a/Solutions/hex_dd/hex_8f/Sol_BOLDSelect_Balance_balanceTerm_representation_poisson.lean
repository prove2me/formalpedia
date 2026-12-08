-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_representation_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:44:06.118035+00:00
-- url     : https://prove2.me/submissions/2f71ea1d-9db4-4db6-b68e-c6167eb3eede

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


/-- `Γ / N_x` as a function of the share `λ` of `y` and the two means. -/
noncomputable def rp_G (t : ℝ × ℝ × ℝ) : ℝ :=
  bu_psi (Real.exp (bu_w t)) t.2.1 + t.1 / (1 - t.1) * bu_psi (Real.exp (bu_w t)) t.2.2

lemma rp_ident (a b p q v : ℝ) (hab : 0 < a + b) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    a * bu_psi v p + b * bu_psi v q =
      (a + b) * bu_psi v (Real.exp ((a * Real.log p + b * Real.log q) / (a + b))) +
        (a * p + b * q - (a + b) * Real.exp ((a * Real.log p + b * Real.log q) / (a + b))) := by
  set L := (a * Real.log p + b * Real.log q) / (a + b) with hL
  have key : (a + b) * L = a * Real.log p + b * Real.log q := by rw [hL]; field_simp
  have hU0 : 0 < Real.exp L := Real.exp_pos _
  unfold bu_psi
  rw [Real.log_div hv.ne' hp.ne', Real.log_div hv.ne' hq.ne', Real.log_div hv.ne' hU0.ne',
    Real.log_exp]
  linear_combination v * key

lemma rp_w (l p q : ℝ) (hl : l < 1) :
    (1 * Real.log p + l / (1 - l) * Real.log q) / (1 + l / (1 - l)) = bu_w (l, p, q) := by
  have h1 : (1 : ℝ) - l ≠ 0 := by linarith
  have h2 : (1 : ℝ) + l / (1 - l) = 1 / (1 - l) := by field_simp; ring
  unfold bu_w; dsimp only
  rw [h2]; field_simp

/-- `G(λ)` is the minimum over `v > 0` of `ψ(v,p) + s ψ(v,q)` with `s = λ/(1-λ)`. -/
lemma rp_G_le (l p q v : ℝ) (hl0 : 0 ≤ l) (hl : l < 1) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    rp_G (l, p, q) ≤ bu_psi v p + l / (1 - l) * bu_psi v q := by
  have hs : 0 ≤ l / (1 - l) := div_nonneg hl0 (by linarith)
  have hab : 0 < 1 + l / (1 - l) := by linarith
  have e1 := rp_ident 1 (l / (1 - l)) p q v hab hp hq hv
  have e2 := rp_ident 1 (l / (1 - l)) p q (Real.exp (bu_w (l, p, q))) hab hp hq (Real.exp_pos _)
  rw [rp_w l p q hl] at e1 e2
  have hz : bu_psi (Real.exp (bu_w (l, p, q))) (Real.exp (bu_w (l, p, q))) = 0 := by
    unfold bu_psi; rw [div_self (Real.exp_pos _).ne', Real.log_one]; ring
  rw [hz, mul_zero, zero_add, one_mul] at e2
  rw [one_mul] at e1
  have hψ := bu_psi_nonneg v (Real.exp (bu_w (l, p, q))) hv (Real.exp_pos _)
  unfold rp_G; dsimp only
  have : 0 ≤ (1 + l / (1 - l)) * bu_psi v (Real.exp (bu_w (l, p, q))) := mul_nonneg hab.le hψ
  linarith

lemma rp_G_mono (l l' p q : ℝ) (hl0 : 0 ≤ l) (hll : l < l') (hl' : l' < 1) (hq : 0 < q)
    (hqp : q < p) : rp_G (l, p, q) < rp_G (l', p, q) := by
  have hp : 0 < p := by linarith
  set U' := Real.exp (bu_w (l', p, q)) with hU'
  have hne : U' ≠ q := bu_ne (l', p, q) hq hqp hl'
  have hψ : 0 < bu_psi U' q := bu_psi_pos _ _ (Real.exp_pos _) hq hne
  have h1 := rp_G_le l p q U' hl0 (by linarith) hp hq (Real.exp_pos _)
  have hs : l / (1 - l) < l' / (1 - l') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : bu_psi U' p + l / (1 - l) * bu_psi U' q < bu_psi U' p + l' / (1 - l') * bu_psi U' q := by
    have := mul_lt_mul_of_pos_right hs hψ; linarith
  calc rp_G (l, p, q) ≤ _ := h1
    _ < _ := h2
    _ = rp_G (l', p, q) := rfl

lemma rp_G_cont (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1) (hq : 0 < t.2.2) (hl : t.1 < 1) :
    ContinuousAt rp_G t := by
  have hp0 : t.2.1 ≠ 0 := hp.ne'
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hpc : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hqc : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hw : ContinuousAt bu_w t :=
    ((continuousAt_const.sub hf).mul (hpc.log hp0)).add (hf.mul (hqc.log hq0))
  have hU : ContinuousAt (fun s => Real.exp (bu_w s)) t := hw.rexp
  have hUp : Real.exp (bu_w t) / t.2.1 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hp0
  have hUq : Real.exp (bu_w t) / t.2.2 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hq0
  have h1 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.1) t :=
    ((hU.mul ((hU.div hpc hp0).log hUp)).sub hU).add hpc
  have h2 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.2) t :=
    ((hU.mul ((hU.div hqc hq0).log hUq)).sub hU).add hqc
  have h3 : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1 / (1 - s.1)) t :=
    hf.div (continuousAt_const.sub hf) (by linarith)
  exact h1.add (h3.mul h2)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (l0 l1 : ℝ) (hl0 : 0 < l0)
    (hl1 : l1 < 1) :
    ∃ r > 0, ∃ T G : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn T (Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))) ∧
      ContinuousOn G (Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)),
        ∀ l' ∈ Icc l0 l1, p.1 < l' → T p < T (l', p.2.1, p.2.2) ∧ G p < G (l', p.2.1, p.2.2)) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)), 0 ≤ T p ∧ 0 ≤ G p) ∧
      ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ x ∈ Icc (μx - r) (μx + r) →
        θ y ∈ Icc (μy - r) (μy + r) → (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 →
        rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
          ENNReal.ofReal (T ((N y : ℝ) / (N x + N y), θ x, θ y)) ∧
        gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * G ((N y : ℝ) / (N x + N y), θ x, θ y)) := by
  set r : ℝ := min μy (μx - μy) / 3 with hr
  have hr0 : 0 < r := by rw [hr]; exact div_pos (lt_min hμy (by linarith)) (by norm_num)
  have hr1 : r < μy := by
    rw [hr]; have := min_le_left μy (μx - μy); linarith
  have hr2 : 2 * r < μx - μy := by
    rw [hr]; have := min_le_right μy (μx - μy); have := lt_min hμy (sub_pos.mpr hxy); linarith
  set Kb := Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)) with hKb
  have hKp : ∀ s ∈ Kb, 0 < s.2.2 ∧ s.2.2 < s.2.1 ∧ 0 < s.1 ∧ s.1 < 1 := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨by linarith [h3.1], by linarith [h3.2, h2.1], by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨r, hr0, bu_F, rp_G, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨a1, a2, -, a4⟩ := hKp s hs
    exact (bu_cont s a1 a2 a4).continuousWithinAt
  · intro s hs
    obtain ⟨a1, a2, -, a4⟩ := hKp s hs
    exact (rp_G_cont s (by linarith) a1 a4).continuousWithinAt
  · intro s hs l' hl' hlt
    obtain ⟨a1, a2, a3, -⟩ := hKp s hs
    have hl'1 : l' < 1 := by linarith [hl'.2]
    exact ⟨bu_mono s.1 l' s.2.1 s.2.2 a3.le hlt hl'1 a1 a2,
      rp_G_mono s.1 l' s.2.1 s.2.2 a3.le hlt hl'1 a1 a2⟩
  · intro s hs
    obtain ⟨a1, a2, a3, a4⟩ := hKp s hs
    refine ⟨bu_F_nonneg s a1 (by linarith), ?_⟩
    unfold rp_G
    have := bu_psi_nonneg (Real.exp (bu_w s)) s.2.1 (Real.exp_pos _) (by linarith)
    have := bu_psi_nonneg (Real.exp (bu_w s)) s.2.2 (Real.exp_pos _) a1
    have : 0 ≤ s.1 / (1 - s.1) := div_nonneg a3.le (by linarith)
    positivity
  · intro N θ hθx hθy hl
    have hpx : 0 < θ x := by linarith [hθx.1]
    have hpy : 0 < θ y := by linarith [hθy.1]
    have hyx : θ y < θ x := by linarith [hθx.1, hθy.2]
    -- both counts are positive
    have hsum : (0 : ℝ) < (N x : ℝ) + N y := by
      by_contra hc
      have h0 : (N x : ℝ) + N y = 0 := le_antisymm (not_lt.mp hc) (by positivity)
      rw [h0, div_zero] at hl; linarith [hl.1]
    have hNy : 0 < N y := by
      by_contra hc
      have : N y = 0 := by omega
      rw [this, Nat.cast_zero, zero_div] at hl; linarith [hl.1]
    have hNx : 0 < N x := by
      by_contra hc
      have : N x = 0 := by omega
      rw [this, Nat.cast_zero, zero_add, div_self (by exact_mod_cast hNy.ne')] at hl
      linarith [hl.2]
    refine ⟨bu_val Fam hFam N θ x y hpx hpy hyx hNx hNy, ?_⟩
    have hN : 0 < N x + N y := by omega
    have hr := (gammaRate_poisson Fam hFam N θ x y hpx hpy hN _ rfl).1
    set t : ℝ × ℝ × ℝ := ((N y : ℝ) / (N x + N y), θ x, θ y) with ht
    have hw : ((N x : ℝ) * Real.log (θ x) + (N y : ℝ) * Real.log (θ y)) / ((N x : ℝ) + (N y : ℝ)) =
        bu_w t := by
      rw [ht]; unfold bu_w; dsimp only; field_simp; ring
    rw [hw] at hr
    have hU0 : 0 < Real.exp (bu_w t) := Real.exp_pos _
    unfold gammaRate
    rw [hr, bu_rate Fam hFam x _ _ hpx hU0, bu_rate Fam hFam y _ _ hpy hU0]
    have k1 := bu_psi_nonneg (Real.exp (bu_w t)) (θ x) hU0 hpx
    have k2 := bu_psi_nonneg (Real.exp (bu_w t)) (θ y) hU0 hpy
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) k1)
        (mul_nonneg (Nat.cast_nonneg _) k2)]
    congr 1
    have hNx' : (0 : ℝ) < N x := by exact_mod_cast hNx
    have hs : t.1 / (1 - t.1) = (N y : ℝ) / N x := by
      rw [ht]; dsimp only
      have h1 : 1 - (N y : ℝ) / (N x + N y) = N x / (N x + N y) := by field_simp; ring
      rw [h1, div_div_div_cancel_right₀ hsum.ne']
    show _ = (N x : ℝ) * (bu_psi (Real.exp (bu_w t)) t.2.1 + t.1 / (1 - t.1) * bu_psi (Real.exp (bu_w t)) t.2.2)
    rw [hs]
    have e1 : t.2.1 = θ x := by rw [ht]
    have e2 : t.2.2 = θ y := by rw [ht]
    rw [e1, e2]
    unfold bu_psi
    field_simp


