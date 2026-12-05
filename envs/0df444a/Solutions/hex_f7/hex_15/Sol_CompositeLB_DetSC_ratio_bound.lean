-- Prove2me | solution 1 for CompositeLB.DetSC.ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:59:25.165963+00:00
-- url     : https://prove2.me/submissions/fde0d843-a800-4679-9f21-d72737e8d744

import Mathlib
import Definitions.hex_26.hex_e9.Def_CompositeLB_DetSC_HardInstance

open CompositeLB.DetSC CompositeLB.DetLip

/-- Stationarity of `x*` along the chain: with `S r = C q^(r+1)`, the linear term vanishes up to the
last boundary term. -/
lemma xstarAux_key (C q μ : ℝ) (hμ : μ * q = (1 - q) ^ 2) (h : ℕ → ℝ) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, (C * q ^ (r - 1 + 1) - C * q ^ (r + 1)) * (h (r - 1) - h r) +
        μ * ∑ r ∈ Finset.range (k + 1), C * q ^ (r + 1) * h r + (C * q - C) * h 0 =
      -(1 - q) * (C * q ^ (k + 1)) * h k := by
  induction k with
  | zero =>
    simp
    linear_combination (C * h 0) * hμ
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    linear_combination ih + (C * q ^ (n + 1) * h (n + 1)) * hμ

lemma xstarAux_avg {m d k : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (lam C zeta : ℝ) (v : ℕ → E d) (delta : Fin m → ℕ → ℝ)
    (hsum : ∀ r ∈ Finset.Icc 1 k,
      ∑ i : Fin m, delta i r = ((m / 2 : ℕ) : ℝ)) (x : E d) :
    hardAvg lam C zeta k v delta x =
      (1 - lam) / 8 * (((m / 2 : ℕ) : ℝ) / m) *
          ((inner ℝ x (v 0)) ^ 2 - 2 * C * inner ℝ x (v 0) +
            zeta * (inner ℝ x (v k)) ^ 2 +
            ∑ r ∈ Finset.Icc 1 k, (inner ℝ x (v (r - 1) - v r)) ^ 2) +
        lam / 2 * ‖x‖ ^ 2 := by
  have h1 := hsum 1 (by simp; omega)
  have hk' := hsum k (by simp; omega)
  have hr : ∑ i : Fin m, ∑ r ∈ Finset.Icc 1 k, delta i r * (inner ℝ x (v (r - 1) - v r)) ^ 2 =
      ((m / 2 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc 1 k, (inner ℝ x (v (r - 1) - v r)) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.sum_mul, hsum r hr]
  have hsplit : ∑ i : Fin m, CompositeLB.DetSC.hardF lam C zeta k v (delta i) x =
      (1 - lam) / 8 * ((∑ i : Fin m, delta i 1) *
          ((inner ℝ x (v 0)) ^ 2 - 2 * C * inner ℝ x (v 0)) +
        (∑ i : Fin m, delta i k) * zeta * (inner ℝ x (v k)) ^ 2 +
        ∑ i : Fin m, ∑ r ∈ Finset.Icc 1 k, delta i r * (inner ℝ x (v (r - 1) - v r)) ^ 2) +
      m * (lam / 2 * ‖x‖ ^ 2) := by
    unfold CompositeLB.DetSC.hardF
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
  unfold hardAvg avgF
  rw [hsplit, h1, hk', hr]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp

lemma xstarAux_gap {m d k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (lam C zeta : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (v : ℕ → CompositeLB.DetLip.E d)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v r))
    (delta : Fin m → ℕ → ℝ)
    (hdelta : ∀ i r, delta i r = 0 ∨ delta i r = 1)
    (hsum : ∀ r ∈ Finset.Icc 1 k,
      ∑ i : Fin m, delta i r = ((m / 2 : ℕ) : ℝ))
    (hzeta : zeta = 1 - qq m lam) :
    (∀ y : CompositeLB.DetLip.E d,
      lam / 2 * ‖y - hardXstar m lam C k v‖ ^ 2 ≤
        hardAvg lam C zeta k v delta y - hardAvg lam C zeta k v delta (hardXstar m lam C k v)) ∧
      hardAvg lam C zeta k v delta (hardXstar m lam C k v) =
        -(lam * C ^ 2 / 8) * (Real.sqrt (bigQ m lam) - 1) ^ 2 := by
  -- scalar facts
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn2 : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m / 2 by omega)
  set n2 : ℝ := ((m / 2 : ℕ) : ℝ) with hn2def
  set A : ℝ := (1 - lam) / 8 * (n2 / m) with hA
  have hApos : 0 < A := by
    have : 0 < 1 - lam := by linarith
    positivity
  set Q := bigQ m lam with hQ
  have hQA : lam * (Q - 1) = 8 * A := by
    rw [hQ, hA]; unfold bigQ; field_simp; ring
  have hQ1 : 1 < Q := by nlinarith
  set s := Real.sqrt Q with hs
  have hss : s * s = Q := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 < s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hQ1
  set q := qq m lam with hq
  have hqs : q = (s - 1) / (s + 1) := rfl
  have hq0 : 0 ≤ q := by rw [hqs]; apply div_nonneg <;> linarith
  have hq1 : q ≤ 1 := by rw [hqs, div_le_one (by linarith)]; linarith
  have hζ : 0 ≤ zeta := by rw [hzeta]; linarith
  set μ := lam / (2 * A) with hμdef
  have h2Aμ : 2 * A * μ = lam := by rw [hμdef]; field_simp
  have hμpos : 0 < μ := by rw [hμdef]; positivity
  clear_value μ A
  have hA' : A = lam * (s * s - 1) / 8 := by rw [hss]; linarith
  have hμ' : μ * (s * s - 1) = 4 := by
    have h := h2Aμ
    rw [hA'] at h
    exact mul_left_cancel₀ hlam.ne' (by linarith)
  have hμ : μ * q = (1 - q) ^ 2 := by
    rw [hqs]
    have : s + 1 ≠ 0 := by linarith
    field_simp
    linear_combination hμ'
  have hAq : A * q = lam * (s - 1) ^ 2 / 8 := by
    rw [hA', hqs]
    have : s + 1 ≠ 0 := by linarith
    field_simp
    ring
  -- inner products with x*
  set S : ℕ → ℝ := fun r => C * q ^ (r + 1) with hSdef
  have hxin : ∀ z : E d, inner ℝ (hardXstar m lam C k v) z =
      ∑ r ∈ Finset.range (k + 1), S r * inner ℝ z (v r) := by
    intro z
    unfold hardXstar
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_smul_left, real_inner_comm]
    simp only [hSdef]; ring
  have hvv : ∀ i j, i ≤ k → j ≤ k → inner ℝ (v i) (v j) = if i = j then (1 : ℝ) else 0 := by
    intro i j hi hj
    have := orthonormal_iff_ite.mp hv ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [Fin.ext_iff] using this
  have hS : ∀ r, r ≤ k → inner ℝ (hardXstar m lam C k v) (v r) = S r := by
    intro r hr
    rw [hxin, Finset.sum_eq_single r]
    · rw [hvv r r hr hr]; simp
    · intro j hj hjr
      rw [real_inner_comm, hvv j r (by simp at hj; omega) hr, if_neg hjr, mul_zero]
    · intro h; simp at h; omega
  set xs := hardXstar m lam C k v with hxs
  have hN : ‖xs‖ ^ 2 = ∑ r ∈ Finset.range (k + 1), S r * S r := by
    rw [← real_inner_self_eq_norm_sq, hxin]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hS r (by simp at hr; omega)]
  have hdiffS : ∑ r ∈ Finset.Icc 1 k, (inner ℝ xs (v (r - 1) - v r)) ^ 2 =
      ∑ r ∈ Finset.Icc 1 k, (C * q ^ (r - 1 + 1) - C * q ^ (r + 1)) *
        (S (r - 1) - S r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    rw [inner_sub_right, hS _ (by omega), hS _ (by omega)]
    simp only [hSdef]; ring
  have keyS := xstarAux_key C q μ hμ S k
  have hS0 : inner ℝ xs (v 0) = S 0 := hS 0 (by omega)
  have hSk : inner ℝ xs (v k) = S k := hS k le_rfl
  have hval : hardAvg lam C zeta k v delta xs = -(A * C * S 0) := by
    rw [xstarAux_avg hk hm0 lam C zeta v delta hsum, ← hA, hN, hdiffS, hS0, hSk]
    have hz : zeta = 1 - q := hzeta
    simp only [hSdef] at keyS ⊢
    rw [hz, ← h2Aμ]
    linear_combination A * keyS
  refine ⟨fun y => ?_, ?_⟩
  · set Y : ℕ → ℝ := fun r => inner ℝ y (v r) with hYdef
    have keyY := xstarAux_key C q μ hμ Y k
    have hdiffY : ∑ r ∈ Finset.Icc 1 k, (inner ℝ y (v (r - 1) - v r)) ^ 2 =
        ∑ r ∈ Finset.Icc 1 k, (Y (r - 1) - Y r) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_sub_right]
    have hI : inner ℝ xs y = ∑ r ∈ Finset.range (k + 1), C * q ^ (r + 1) * Y r := hxin y
    have hexp : ∑ r ∈ Finset.Icc 1 k, ((Y (r - 1) - Y r) - (S (r - 1) - S r)) ^ 2 =
        ∑ r ∈ Finset.Icc 1 k, (Y (r - 1) - Y r) ^ 2 -
          2 * ∑ r ∈ Finset.Icc 1 k, (C * q ^ (r - 1 + 1) - C * q ^ (r + 1)) * (Y (r - 1) - Y r) +
          ∑ r ∈ Finset.Icc 1 k, (C * q ^ (r - 1 + 1) - C * q ^ (r + 1)) * (S (r - 1) - S r) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hSdef]; ring
    have hsq : 0 ≤ ∑ r ∈ Finset.Icc 1 k, ((Y (r - 1) - Y r) - (S (r - 1) - S r)) ^ 2 :=
      Finset.sum_nonneg fun r _ => sq_nonneg _
    have hnd : ‖y - xs‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y xs + ‖xs‖ ^ 2 := norm_sub_sq_real y xs
    have hnd0 : 0 ≤ ‖y - xs‖ ^ 2 := sq_nonneg _
    rw [real_inner_comm, hI, hN] at hnd
    rw [hval, xstarAux_avg hk hm0 lam C zeta v delta hsum, ← hA, hdiffY]
    have hz : zeta = 1 - q := hzeta
    have hY0 : inner ℝ y (v 0) = Y 0 := rfl
    have hYk : inner ℝ y (v k) = Y k := rfl
    rw [hY0, hYk]
    simp only [hSdef] at keyS keyY hexp hsq hnd ⊢
    rw [hz] at hζ ⊢
    have hid : A * (Y 0 ^ 2 - 2 * C * Y 0 + (1 - q) * Y k ^ 2 +
          ∑ r ∈ Finset.Icc 1 k, (Y (r - 1) - Y r) ^ 2) + lam / 2 * ‖y‖ ^ 2 -
        -(A * C * (C * q ^ (0 + 1))) =
        A * ∑ x ∈ Finset.Icc 1 k, (Y (x - 1) - Y x - (C * q ^ (x - 1 + 1) - C * q ^ (x + 1))) ^ 2 +
          A * (Y 0 - C * q) ^ 2 + A * (1 - q) * (Y k - C * q ^ (k + 1)) ^ 2 +
          A * μ * ‖y - xs‖ ^ 2 := by
      rw [hexp, hnd]
      linear_combination 2 * A * keyY - A * keyS - (‖y‖ ^ 2 / 2) * h2Aμ
    have hlm : lam / 2 * ‖y - xs‖ ^ 2 = A * μ * ‖y - xs‖ ^ 2 := by rw [← h2Aμ]; ring
    have := mul_nonneg hApos.le hsq
    have := mul_nonneg (mul_nonneg hApos.le hζ) (sq_nonneg (Y k - C * q ^ (k + 1)))
    have := mul_nonneg hApos.le (sq_nonneg (Y 0 - C * q))
    linarith
  · rw [hval]
    simp only [hSdef]
    have : A * C * (C * q ^ (0 + 1)) = C ^ 2 * (A * q) := by ring
    rw [this, hAq]
    ring

lemma ratioAux_geom (q : ℝ) (t : ℕ) : ∀ k, t ≤ k →
    (1 - q ^ 2) * ∑ r ∈ Finset.Icc t k, q ^ (2 * r + 2) = q ^ (2 * t + 2) - q ^ (2 * k + 4) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp; ring
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma ratioAux_bessel {d k : ℕ} (v : ℕ → E d) (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v r))
    (t : ℕ) (w : E d) :
    ∑ r ∈ Finset.Icc t k, (inner ℝ w (v r)) ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := hv.sum_inner_products_le w (s := Finset.univ.filter (fun i : Fin (k + 1) => t ≤ (i : ℕ)))
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if t ≤ i then ‖(inner ℝ (v i) w : ℝ)‖ ^ 2 else 0),
    ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext r; simp; omega
  · intro r _; rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

theorem solution {m d k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (lam C zeta : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (hC : C ≠ 0)
    (v : ℕ → CompositeLB.DetLip.E d)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v r))
    (delta : Fin m → ℕ → ℝ)
    (hdelta : ∀ i r, delta i r = 0 ∨ delta i r = 1)
    (hsum : ∀ r ∈ Finset.Icc 1 k,
      ∑ i : Fin m, delta i r = ((m / 2 : ℕ) : ℝ))
    (hzeta : zeta = 1 - qq m lam)
    (t : ℕ) (ht : t ≤ k) (x : CompositeLB.DetLip.E d)
    (hx : ∀ r, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    (hardAvg lam C zeta k v delta x -
        hardAvg lam C zeta k v delta (hardXstar m lam C k v)) /
      (hardAvg lam C zeta k v delta 0 -
        hardAvg lam C zeta k v delta (hardXstar m lam C k v)) ≥
      ((qq m lam) ^ (2 * t) - (qq m lam) ^ (2 * k + 2)) /
        Real.sqrt (bigQ m lam) := by
  obtain ⟨hgap, hval⟩ := xstarAux_gap hm hk lam C zeta hlam hlam1 v hv delta hdelta hsum hzeta
  have hf0 : hardAvg lam C zeta k v delta 0 = 0 := by
    rw [xstarAux_avg hk (by omega) lam C zeta v delta hsum]; simp
  have hN := hgap x
  rw [hf0, hval]
  set xs := hardXstar m lam C k v with hxs
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn2 : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m / 2 by omega)
  have hQ1 : 1 < bigQ m lam := by
    unfold bigQ
    have h1 : 0 < ((m / 2 : ℕ) : ℝ) / m := by positivity
    have h2 : 1 < 1 / lam := one_lt_one_div hlam hlam1
    nlinarith
  set Q := bigQ m lam with hQ
  set s := Real.sqrt Q with hs
  have hs1 : 1 < s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hQ1
  set q := qq m lam with hq
  have hqs : q = (s - 1) / (s + 1) := rfl
  -- inner products of x* with the directions
  have hvv : ∀ i j, i ≤ k → j ≤ k → inner ℝ (v i) (v j) = if i = j then (1 : ℝ) else 0 := by
    intro i j hi hj
    have := orthonormal_iff_ite.mp hv ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [Fin.ext_iff] using this
  have hS : ∀ r, r ≤ k → inner ℝ xs (v r) = C * q ^ (r + 1) := by
    intro r hr
    rw [hxs]
    unfold hardXstar
    rw [real_inner_smul_left, sum_inner, Finset.sum_eq_single r]
    · rw [real_inner_smul_left, hvv r r hr hr, if_pos rfl, mul_one]
    · intro j hj hjr
      rw [real_inner_smul_left, hvv j r (by simp at hj; omega) hr, if_neg hjr, mul_zero]
    · intro h; simp at h; omega
  set Sg := ∑ r ∈ Finset.Icc t k, q ^ (2 * r + 2) with hSg
  have hB := ratioAux_bessel v hv t (x - xs)
  have hBs : ∑ r ∈ Finset.Icc t k, (inner ℝ (x - xs) (v r)) ^ 2 = C ^ 2 * Sg := by
    rw [hSg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    rw [inner_sub_left, hx r hr.1 hr.2, hS r hr.2]
    ring
  have hgeom := ratioAux_geom q t k ht
  have h4 : 4 * s * Sg = (s - 1) ^ 2 * (q ^ (2 * t) - q ^ (2 * k + 2)) := by
    have hG : q ^ (2 * t + 2) - q ^ (2 * k + 4) = q ^ 2 * (q ^ (2 * t) - q ^ (2 * k + 2)) := by
      ring
    rw [hG] at hgeom
    have hne : s + 1 ≠ 0 := by linarith
    have hq2 : q ^ 2 * (s + 1) ^ 2 = (s - 1) ^ 2 := by rw [hqs]; field_simp
    have h1q : (1 - q ^ 2) * (s + 1) ^ 2 = 4 * s := by rw [hqs]; field_simp; ring
    linear_combination (s + 1) ^ 2 * hgeom - Sg * h1q +
      (q ^ (2 * t) - q ^ (2 * k + 2)) * hq2
  have hD : 0 < 0 - -(lam * C ^ 2 / 8) * (s - 1) ^ 2 := by
    have : 0 < (s - 1) ^ 2 := by nlinarith
    have : 0 < C ^ 2 := by positivity
    nlinarith [mul_pos hlam this]
  rw [ge_iff_le, div_le_div_iff₀ (by linarith) hD]
  have hlow : lam / 2 * (C ^ 2 * Sg) ≤
      hardAvg lam C zeta k v delta x - -(lam * C ^ 2 / 8) * (s - 1) ^ 2 := by
    rw [← hBs]; nlinarith
  have hs0 : 0 ≤ s := by linarith
  have := mul_le_mul_of_nonneg_right hlow hs0
  linear_combination this - (lam * C ^ 2 / 8) * h4
