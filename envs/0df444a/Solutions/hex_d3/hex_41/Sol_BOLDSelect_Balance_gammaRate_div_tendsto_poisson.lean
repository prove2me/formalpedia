-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_div_tendsto_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:39:14.592117+00:00
-- url     : https://prove2.me/submissions/e8ba8163-330d-44ec-9f86-b843607e42d0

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


noncomputable def pw_psi (v s : ℝ) : ℝ := v * Real.log (v / s) - v + s

lemma pw_psi_nonneg (v s : ℝ) (hv : 0 < v) (hs : 0 < s) : 0 ≤ pw_psi v s :=
  bu_psi_nonneg v s hv hs

lemma pw_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v s : ℝ) (hs : 0 < s) (hv : 0 < v) :
    rateE Fam x v s = ENNReal.ofReal (pw_psi v s) :=
  bu_rate Fam hFam x v s hs hv

lemma pw_U_mem (A B p q : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hp : 0 < p) (hq : 0 < q) :
    Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) ∈ uIcc p q := by
  set L := (A * Real.log p + B * Real.log q) / (A + B) with hL
  have key : (A + B) * L = A * Real.log p + B * Real.log q := by rw [hL]; field_simp
  rcases le_total p q with h | h
  · have hl : Real.log p ≤ Real.log q := Real.log_le_log hp h
    rw [uIcc_of_le h]
    have h1 : Real.log p ≤ L := by nlinarith
    have h2 : L ≤ Real.log q := by nlinarith
    constructor
    · calc p = Real.exp (Real.log p) := (Real.exp_log hp).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h1
    · calc Real.exp L ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr h2
        _ = q := Real.exp_log hq
  · have hl : Real.log q ≤ Real.log p := Real.log_le_log hq h
    rw [uIcc_of_ge h]
    have h1 : Real.log q ≤ L := by nlinarith
    have h2 : L ≤ Real.log p := by nlinarith
    constructor
    · calc q = Real.exp (Real.log q) := (Real.exp_log hq).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h1
    · calc Real.exp L ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr h2
        _ = p := Real.exp_log hp

lemma pw_root_mem {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) := by
  rcases Nat.eq_zero_or_pos (N x + N y) with h0 | hN
  · have hx0 : N x = 0 := by omega
    have hy0 : N y = 0 := by omega
    have hex : ∃ u ∈ uIcc (θ x) (θ y),
        (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
      ⟨θ x, left_mem_uIcc, by rw [hx0, hy0]; simp⟩
    unfold root
    rw [dif_pos hex]
    exact hex.choose_spec.1
  · rw [(gammaRate_poisson Fam hFam N θ x y hθx hθy hN _ rfl).1]
    exact pw_U_mem _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hN) hθx hθy

lemma pw_pos_of_mem (p q u : ℝ) (hp : 0 < p) (hq : 0 < q) (hu : u ∈ uIcc p q) : 0 < u := by
  rcases le_total p q with h | h
  · rw [uIcc_of_le h] at hu; linarith [hu.1]
  · rw [uIcc_of_ge h] at hu; linarith [hu.1]

lemma pw_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y) :
    gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * pw_psi (root Fam N θ x y) (θ x) +
      (N y : ℝ) * pw_psi (root Fam N θ x y) (θ y)) := by
  have hu := pw_pos_of_mem _ _ _ hθx hθy (pw_root_mem Fam hFam N θ x y hθx hθy)
  unfold gammaRate
  rw [pw_rate Fam hFam x _ _ hθx hu, pw_rate Fam hFam y _ _ hθy hu,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (pw_psi_nonneg _ _ hu hθx))
      (mul_nonneg (Nat.cast_nonneg _) (pw_psi_nonneg _ _ hu hθy)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]


/-- real-weight version of the minimisation identity: `a ψ(v,p) + b ψ(v,q)` exceeds its value at the
weighted geometric mean `U` by `(a+b) ψ(v,U)`. -/
lemma dt_ident (a b p q v : ℝ) (hab : 0 < a + b) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    a * pw_psi v p + b * pw_psi v q =
      (a + b) * pw_psi v (Real.exp ((a * Real.log p + b * Real.log q) / (a + b))) +
        (a * p + b * q - (a + b) * Real.exp ((a * Real.log p + b * Real.log q) / (a + b))) := by
  set L := (a * Real.log p + b * Real.log q) / (a + b) with hL
  have key : (a + b) * L = a * Real.log p + b * Real.log q := by rw [hL]; field_simp
  have hU0 : 0 < Real.exp L := Real.exp_pos _
  unfold pw_psi
  rw [Real.log_div hv.ne' hp.ne', Real.log_div hv.ne' hq.ne', Real.log_div hv.ne' hU0.ne',
    Real.log_exp]
  linear_combination v * key

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (xstar x : Fin M) (μs μx αs αx : ℝ)
    (hμx : 0 < μx) (hlt : μx < μs) (hαs : 0 < αs) (hαx : 0 < αx)
    (hNs : Tendsto (fun n => (N n xstar : ℝ) / n) atTop (𝓝 αs))
    (hNx : Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 αx))
    (hθs : Tendsto (fun n => θ n xstar) atTop (𝓝 μs))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar x / n) atTop
      (𝓝 (⨅ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
        ENNReal.ofReal αx * rateE Fam x v μx)) := by
  have hμs : 0 < μs := hμx.trans hlt
  have hαsx : 0 < αs + αx := by linarith
  set L : ℝ := (αs * Real.log μs + αx * Real.log μx) / (αs + αx) with hL
  set U : ℝ := Real.exp L with hU
  set V : ℝ := αs * μs + αx * μx - (αs + αx) * U with hV
  have hUmem : U ∈ Icc μx μs := by
    have := pw_U_mem αs αx μs μx hαs.le hαx.le hαsx hμs hμx
    rwa [uIcc_of_ge hlt.le] at this
  -- the value of the rate at a point `v ∈ [μx, μs]`
  have hval : ∀ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
      ENNReal.ofReal αx * rateE Fam x v μx =
        ENNReal.ofReal (αs * pw_psi v μs + αx * pw_psi v μx) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    rw [pw_rate Fam hFam xstar v μs hμs hv0, pw_rate Fam hFam x v μx hμx hv0,
      ← ENNReal.ofReal_mul hαs.le, ← ENNReal.ofReal_mul hαx.le,
      ← ENNReal.ofReal_add (mul_nonneg hαs.le (pw_psi_nonneg _ _ hv0 hμs))
        (mul_nonneg hαx.le (pw_psi_nonneg _ _ hv0 hμx))]
  have hinf : (⨅ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
      ENNReal.ofReal αx * rateE Fam x v μx) = ENNReal.ofReal V := by
    apply le_antisymm
    · refine (iInf₂_le U hUmem).trans (le_of_eq ?_)
      rw [hval U hUmem]
      congr 1
      have hU0 : 0 < U := Real.exp_pos _
      rw [dt_ident αs αx μs μx U hαsx hμs hμx hU0]
      have : pw_psi U U = 0 := by
        unfold pw_psi; rw [div_self hU0.ne', Real.log_one]; ring
      rw [this, mul_zero, zero_add]
    · refine le_iInf₂ (fun v hv => ?_)
      rw [hval v hv]
      apply ENNReal.ofReal_le_ofReal
      have hv0 : 0 < v := by linarith [hv.1]
      rw [dt_ident αs αx μs μx v hαsx hμs hμx hv0]
      have := pw_psi_nonneg v U hv0 (Real.exp_pos _)
      have : 0 ≤ (αs + αx) * pw_psi v U := mul_nonneg hαsx.le this
      linarith
  rw [hinf]
  -- eventually the closed form holds
  set a : ℕ → ℝ := fun n => (N n xstar : ℝ) / n with ha
  set b : ℕ → ℝ := fun n => (N n x : ℝ) / n with hb
  set F : ℕ → ℝ := fun n => a n * θ n xstar + b n * θ n x - (a n + b n) *
    Real.exp ((a n * Real.log (θ n xstar) + b n * Real.log (θ n x)) / (a n + b n)) with hF
  have ev1 : ∀ᶠ n in atTop, 0 < θ n xstar := hθs.eventually (lt_mem_nhds hμs)
  have ev2 : ∀ᶠ n in atTop, 0 < θ n x := hθx.eventually (lt_mem_nhds hμx)
  have ev3 : ∀ᶠ n in atTop, 0 < a n := hNs.eventually (lt_mem_nhds hαs)
  have ev4 : ∀ᶠ n in atTop, 0 < b n := hNx.eventually (lt_mem_nhds hαx)
  have heq : ∀ᶠ n in atTop, ENNReal.ofReal (F n) = gammaRate Fam (N n) (θ n) xstar x / n := by
    filter_upwards [ev1, ev2, ev3, ev4, eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hNs0 : 0 < N n xstar := by
      by_contra hc; push_neg at hc
      have : N n xstar = 0 := by omega
      rw [ha] at h3; simp only [this, Nat.cast_zero, zero_div, lt_irrefl] at h3
    have hN : 0 < N n xstar + N n x := by omega
    obtain ⟨-, hg⟩ := gammaRate_poisson Fam hFam (N n) (θ n) xstar x h1 h2 hN _ rfl
    rw [hg, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hnR]
    congr 1
    have e1 : a n = (N n xstar : ℝ) / n := rfl
    have e2 : b n = (N n x : ℝ) / n := rfl
    rw [hF]; dsimp only; rw [e1, e2]
    have hS : ((N n xstar : ℝ) / n + (N n x : ℝ) / n) = ((N n xstar : ℝ) + N n x) / n := by ring
    have hS0 : (0 : ℝ) < (N n xstar : ℝ) + N n x := by exact_mod_cast hN
    have hW : ((N n xstar : ℝ) / n * Real.log (θ n xstar) + (N n x : ℝ) / n * Real.log (θ n x)) /
        ((N n xstar : ℝ) / n + (N n x : ℝ) / n) =
        ((N n xstar : ℝ) * Real.log (θ n xstar) + (N n x : ℝ) * Real.log (θ n x)) /
        ((N n xstar : ℝ) + N n x) := by
      rw [hS]; field_simp
    rw [hW]; field_simp
  refine Tendsto.congr' heq (ENNReal.tendsto_ofReal ?_)
  have hls : Tendsto (fun n => Real.log (θ n xstar)) atTop (𝓝 (Real.log μs)) := hθs.log hμs.ne'
  have hlx : Tendsto (fun n => Real.log (θ n x)) atTop (𝓝 (Real.log μx)) := hθx.log hμx.ne'
  have hab : Tendsto (fun n => a n + b n) atTop (𝓝 (αs + αx)) := hNs.add hNx
  have hw : Tendsto (fun n => (a n * Real.log (θ n xstar) + b n * Real.log (θ n x)) / (a n + b n))
      atTop (𝓝 L) := ((hNs.mul hls).add (hNx.mul hlx)).div hab hαsx.ne'
  exact ((hNs.mul hθs).add (hNx.mul hθx)).sub (hab.mul hw.rexp)


