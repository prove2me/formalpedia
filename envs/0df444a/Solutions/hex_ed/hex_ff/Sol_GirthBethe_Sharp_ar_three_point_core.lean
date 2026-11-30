-- Prove2me | solution 1 for GirthBethe.Sharp.ar_three_point_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:17.739612+00:00
-- url     : https://prove2.me/submissions/a44fd120-1708-42f2-8823-6361eff15bcf

import Mathlib

namespace GBx_ARC
open Real

noncomputable def phi (q s : ℝ) : ℝ :=
  q * log q + s * log s - (1 - q + s) * log (1 - q) - (1 + q - s) * log (1 - s) -
    2 * ((q + s) * log (q + s))

def chk (M ae be m3 x3 m4 x4 m5 x5 : ℕ) : Bool :=
  Nat.ble (ae ^ ae * be ^ be * M ^ (m3 + m4 + m5)) (2 ^ M * x3 ^ m3 * x4 ^ m4 * x5 ^ m5 * M ^ (ae + be))

/-- (a/M) log(a/M) = (a log a - a log M)/M, valid also for a = 0. -/
lemma term_eq (a M : ℕ) (hM : 0 < M) :
    ((a : ℝ) / M) * log ((a : ℝ) / M) = ((a : ℝ) * log a - a * log M) / M := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [log_div (by positivity) (by positivity)]; field_simp

lemma key (M ae be m3 x3 m4 x4 m5 x5 : ℕ) (hM : 0 < M) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (h : chk M ae be m3 x3 m4 x4 m5 x5 = true) :
    ((ae : ℝ) / M) * log ((ae : ℝ) / M) + ((be : ℝ) / M) * log ((be : ℝ) / M)
      - ((m3 : ℝ) / M) * log ((x3 : ℝ) / M) - ((m4 : ℝ) / M) * log ((x4 : ℝ) / M)
      - ((m5 : ℝ) / M) * log ((x5 : ℝ) / M) ≤ log 2 := by
  have hn : ae ^ ae * be ^ be * M ^ (m3 + m4 + m5) ≤ 2 ^ M * x3 ^ m3 * x4 ^ m4 * x5 ^ m5 * M ^ (ae + be) := by
    simpa [chk] using h
  have hr : ((ae ^ ae * be ^ be * M ^ (m3 + m4 + m5) : ℕ) : ℝ) ≤
      ((2 ^ M * x3 ^ m3 * x4 ^ m4 * x5 ^ m5 * M ^ (ae + be) : ℕ) : ℝ) := by exact_mod_cast hn
  push_cast at hr
  have hpa : (0 : ℝ) < (ae : ℝ) ^ ae := by
    rcases Nat.eq_zero_or_pos ae with rfl | ha
    · simp
    · positivity
  have hpb : (0 : ℝ) < (be : ℝ) ^ be := by
    rcases Nat.eq_zero_or_pos be with rfl | ha
    · simp
    · positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h3r : (0 : ℝ) < x3 := by exact_mod_cast h3
  have h4r : (0 : ℝ) < x4 := by exact_mod_cast h4
  have h5r : (0 : ℝ) < x5 := by exact_mod_cast h5
  have hl := Real.log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow] at hl
  rw [term_eq ae M hM, term_eq be M hM, log_div h3r.ne' hMr.ne', log_div h4r.ne' hMr.ne',
    log_div h5r.ne' hMr.ne']
  rw [← sub_nonneg]
  have : log 2 - (((ae : ℝ) * log ae - ae * log M) / M + ((be : ℝ) * log be - be * log M) / M
      - (m3 : ℝ) / M * (log x3 - log M) - (m4 : ℝ) / M * (log x4 - log M)
      - (m5 : ℝ) / M * (log x5 - log M)) =
      ((M : ℝ) * log 2 + m3 * log x3 + m4 * log x4 + m5 * log x5 + (ae + be) * log M
        - (ae * log ae + be * log be + (m3 + m4 + m5) * log M)) / M := by
    field_simp; ring
  rw [this]; apply div_nonneg _ hMr.le; push_cast at hl; linarith


lemma bound3 (q s q0 q1 s1 : ℝ) (h0 : 0 ≤ q0) (hq0 : q0 ≤ q) (hq1 : q ≤ q1) (hs1 : s ≤ s1)
    (hs : 0 ≤ s) (h1 : q1 < 1) :
    -((1 - q + s) * log (1 - q)) ≤ -((1 - q0 + s1) * log (1 - q1)) := by
  have hlq : log (1 - q1) ≤ log (1 - q) := log_le_log (by linarith) (by linarith)
  have hl0 : log (1 - q) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have A : (1 - q + s) * (-log (1 - q)) ≤ (1 - q0 + s1) * (-log (1 - q)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have B : (1 - q0 + s1) * (-log (1 - q)) ≤ (1 - q0 + s1) * (-log (1 - q1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

lemma log_small (u1 : ℝ) (hpos : 0 < u1) (hsmall : u1 ≤ 9 / 25) : log u1 ≤ -1 := by
  have he : exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : log u1 ≤ log (9 / 25) := log_le_log hpos hsmall
  have h2 : log (9 / 25 : ℝ) < -1 := by
    rw [show (9 / 25 : ℝ) = (25 / 9)⁻¹ by norm_num, Real.log_inv]
    have : 1 < log (25 / 9 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he
    linarith
  linarith

lemma bound5a (u u1 : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ u1) (hsmall : u1 ≤ 9 / 25) (hpos : 0 < u1) :
    u1 * log u1 ≤ u * log u := by
  have hl := log_small u1 hpos hsmall
  rcases hu.lt_or_eq with hu' | rfl
  · have h1 : 1 - (u / u1)⁻¹ ≤ log (u / u1) := Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [log_div hu'.ne' hpos.ne', inv_div] at h1
    have h2 : u * (1 - u1 / u) = u - u1 := by field_simp
    have h3 : u * (1 - u1 / u) ≤ u * (log u - log u1) := mul_le_mul_of_nonneg_left h1 hu
    nlinarith
  · simp; nlinarith

lemma bound5b (u u0 u1 : ℝ) (h0 : 0 < u0) (hu0 : u0 ≤ u) (hu1 : u ≤ u1) (h1 : u1 ≤ 1) :
    u1 * log u0 ≤ u * log u := by
  have hl0 : log u0 ≤ 0 := log_nonpos h0.le (by linarith)
  have hl : log u0 ≤ log u := log_le_log h0 hu0
  have A : u1 * log u0 ≤ u * log u0 := by nlinarith
  have B : u * log u0 ≤ u * log u := mul_le_mul_of_nonneg_left hl (by linarith)
  linarith

def cellChk' (M a0 a1 b0 b1 : ℕ) (opt : Bool) : Bool :=
  Nat.blt a1 M && Nat.blt b1 M && Nat.ble (a1 + b1) M &&
  (if opt then Nat.blt 0 (a0 + b0) else Nat.ble (25 * (a1 + b1)) (9 * M) && Nat.blt 0 (a1 + b1)) &&
  chk M a0 b0 (M - a0 + b1) (M - a1) (M + a1 - b0) (M - b1) (2 * (a1 + b1))
    (if opt then a0 + b0 else a1 + b1) &&
  chk M a0 b1 (M - a0 + b1) (M - a1) (M + a1 - b0) (M - b1) (2 * (a1 + b1))
    (if opt then a0 + b0 else a1 + b1) &&
  chk M a1 b0 (M - a0 + b1) (M - a1) (M + a1 - b0) (M - b1) (2 * (a1 + b1))
    (if opt then a0 + b0 else a1 + b1) &&
  chk M a1 b1 (M - a0 + b1) (M - a1) (M + a1 - b0) (M - b1) (2 * (a1 + b1))
    (if opt then a0 + b0 else a1 + b1)

lemma cell_sound' (M a0 a1 b0 b1 : ℕ) (opt : Bool) (hM : 0 < M)
    (h : cellChk' M a0 a1 b0 b1 opt = true) (q s : ℝ)
    (hq0 : (a0 : ℝ) / M ≤ q) (hq1 : q ≤ (a1 : ℝ) / M)
    (hs0 : (b0 : ℝ) / M ≤ s) (hs1 : s ≤ (b1 : ℝ) / M) : phi q s ≤ log 2 := by
  simp only [cellChk', Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha1, hb1⟩, hab⟩, hopt⟩, c00⟩, c01⟩, c10⟩, c11⟩ := h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have ha01 : (a0 : ℝ) ≤ a1 := by
    have := hq0.trans hq1; rwa [div_le_div_iff_of_pos_right hMr] at this
  have hb01 : (b0 : ℝ) ≤ b1 := by
    have := hs0.trans hs1; rwa [div_le_div_iff_of_pos_right hMr] at this
  have ha01n : a0 ≤ a1 := by exact_mod_cast ha01
  have hb01n : b0 ≤ b1 := by exact_mod_cast hb01
  have hq1lt : (a1 : ℝ) / M < 1 := by
    rw [div_lt_one hMr]; exact_mod_cast ha1
  have hs1lt : (b1 : ℝ) / M < 1 := by
    rw [div_lt_one hMr]; exact_mod_cast hb1
  have hq00 : (0 : ℝ) ≤ (a0 : ℝ) / M := by positivity
  have hs00 : (0 : ℝ) ≤ (b0 : ℝ) / M := by positivity
  have hq : 0 ≤ q := hq00.trans hq0
  have hs : 0 ≤ s := hs00.trans hs0
  -- casts of the coefficient naturals
  have e3 : ((M - a0 + b1 : ℕ) : ℝ) / M = 1 - (a0 : ℝ) / M + (b1 : ℝ) / M := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; field_simp
  have f3 : ((M - a1 : ℕ) : ℝ) / M = 1 - (a1 : ℝ) / M := by
    rw [Nat.cast_sub (by omega)]; field_simp
  have e4 : ((M + a1 - b0 : ℕ) : ℝ) / M = 1 + (a1 : ℝ) / M - (b0 : ℝ) / M := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]; field_simp
  have f4 : ((M - b1 : ℕ) : ℝ) / M = 1 - (b1 : ℝ) / M := by
    rw [Nat.cast_sub (by omega)]; field_simp
  have e5 : ((2 * (a1 + b1) : ℕ) : ℝ) / M = 2 * ((a1 : ℝ) / M + (b1 : ℝ) / M) := by
    push_cast; field_simp
  -- bound on the u term
  have B5 : -2 * ((q + s) * log (q + s)) ≤
      -(((2 * (a1 + b1) : ℕ) : ℝ) / M) * log (((if opt then a0 + b0 else a1 + b1 : ℕ) : ℝ) / M) := by
    rw [e5]
    cases opt
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hopt ⊢
      replace hopt := hopt.1
      have hu1 : ((a1 + b1 : ℕ) : ℝ) / M = (a1 : ℝ) / M + (b1 : ℝ) / M := by push_cast; ring
      rw [hu1]
      have hsm : (a1 : ℝ) / M + (b1 : ℝ) / M ≤ 9 / 25 := by
        rw [← add_div, div_le_iff₀ hMr]
        have : ((25 * (a1 + b1) : ℕ) : ℝ) ≤ ((9 * M : ℕ) : ℝ) := by exact_mod_cast hopt
        push_cast at this; linarith
      by_cases hz : (a1 : ℝ) / M + (b1 : ℝ) / M = 0
      · have : q + s = 0 := by linarith
        rw [this, hz]; simp
      have hpos : 0 < (a1 : ℝ) / M + (b1 : ℝ) / M := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      have := bound5a (q + s) _ (by linarith) (by linarith) hsm hpos
      linarith
    · simp only [if_true, Nat.blt_eq] at hopt ⊢
      have hu0 : ((a0 + b0 : ℕ) : ℝ) / M = (a0 : ℝ) / M + (b0 : ℝ) / M := by push_cast; ring
      rw [hu0]
      have hpos : 0 < (a0 : ℝ) / M + (b0 : ℝ) / M := by
        rw [← add_div]; apply div_pos _ hMr; exact_mod_cast hopt
      have := bound5b (q + s) _ (((a1 : ℝ) / M + (b1 : ℝ) / M)) hpos (by linarith) (by linarith)
        (by
          rw [← add_div, div_le_one hMr]
          exact_mod_cast hab)
      linarith
  have B3 := bound3 q s _ _ _ hq00 hq0 hq1 hs1 hs hq1lt
  have B4 := bound3 s q _ _ _ hs00 hs0 hs1 hq1 hq hs1lt
  have hLq := Real.convexOn_mul_log.le_max_of_mem_Icc (Set.mem_Ici.2 hq00)
    (Set.mem_Ici.2 (hq00.trans (hq0.trans hq1))) ⟨hq0, hq1⟩
  have hLs := Real.convexOn_mul_log.le_max_of_mem_Icc (Set.mem_Ici.2 hs00)
    (Set.mem_Ici.2 (hs00.trans (hs0.trans hs1))) ⟨hs0, hs1⟩
  have hx3 : 0 < M - a1 := by omega
  have hx4 : 0 < M - b1 := by omega
  have hx5 : 0 < (if opt then a0 + b0 else a1 + b1) := by
    cases opt
    · simp only [Bool.false_eq_true, if_false]
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hopt
      exact hopt.2
    · simpa using hopt
  have K := fun ae be (hc : chk M ae be (M - a0 + b1) (M - a1) (M + a1 - b0) (M - b1) (2 * (a1 + b1))
      (if opt then a0 + b0 else a1 + b1) = true) =>
    key M ae be _ _ _ _ _ _ hM hx3 hx4 hx5 hc
  rw [e3, f3, e4, f4] at K
  unfold phi
  rcases le_total ((a0 : ℝ) / M * log ((a0 : ℝ) / M)) ((a1 : ℝ) / M * log ((a1 : ℝ) / M)) with ha | ha <;>
  rcases le_total ((b0 : ℝ) / M * log ((b0 : ℝ) / M)) ((b1 : ℝ) / M * log ((b1 : ℝ) / M)) with hb | hb
  · have := K a1 b1 c11; rw [max_eq_right ha] at hLq; rw [max_eq_right hb] at hLs; linarith
  · have := K a1 b0 c10; rw [max_eq_right ha] at hLq; rw [max_eq_left hb] at hLs; linarith
  · have := K a0 b1 c01; rw [max_eq_left ha] at hLq; rw [max_eq_right hb] at hLs; linarith
  · have := K a0 b0 c00; rw [max_eq_left ha] at hLq; rw [max_eq_left hb] at hLs; linarith


inductive CTree where
  | leaf (opt : Bool)
  | node (c00 c01 c10 c11 : CTree)

def treeChk : CTree → ℕ → ℕ → ℕ → Bool
  | .leaf o, D, i, j => cellChk' (25 * 2 ^ D) (11 * i) (11 * (i + 1)) (11 * j) (11 * (j + 1)) o
  | .node t00 t01 t10 t11, D, i, j =>
      treeChk t00 (D + 1) (2 * i) (2 * j) && treeChk t01 (D + 1) (2 * i) (2 * j + 1) &&
      treeChk t10 (D + 1) (2 * i + 1) (2 * j) && treeChk t11 (D + 1) (2 * i + 1) (2 * j + 1)

lemma half_eq (D i : ℕ) : (11 * ((2 * i : ℕ) : ℝ)) / (25 * 2 ^ (D + 1)) = 11 * (i : ℝ) / (25 * 2 ^ D) := by
  push_cast; rw [pow_succ]; field_simp

lemma half_eq' (D i : ℕ) : (11 * ((2 * i + 1 + 1 : ℕ) : ℝ)) / (25 * 2 ^ (D + 1)) =
    11 * ((i + 1 : ℕ) : ℝ) / (25 * 2 ^ D) := by
  push_cast; rw [pow_succ]; field_simp; ring

lemma tree_sound (t : CTree) : ∀ (D i j : ℕ), treeChk t D i j = true → ∀ q s : ℝ,
    11 * (i : ℝ) / (25 * 2 ^ D) ≤ q → q ≤ 11 * ((i + 1 : ℕ) : ℝ) / (25 * 2 ^ D) →
    11 * (j : ℝ) / (25 * 2 ^ D) ≤ s → s ≤ 11 * ((j + 1 : ℕ) : ℝ) / (25 * 2 ^ D) →
    phi q s ≤ log 2 := by
  induction t with
  | leaf o =>
    intro D i j h q s h1 h2 h3 h4
    unfold treeChk at h
    refine cell_sound' _ _ _ _ _ o (by positivity) h q s ?_ ?_ ?_ ?_ <;> push_cast at h1 h2 h3 h4 ⊢ <;>
      assumption
  | node t00 t01 t10 t11 ih00 ih01 ih10 ih11 =>
    intro D i j h q s h1 h2 h3 h4
    simp only [treeChk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨g00, g01⟩, g10⟩, g11⟩ := h
    have hm : ∀ k : ℕ, 11 * ((2 * k + 1 : ℕ) : ℝ) / (25 * 2 ^ (D + 1)) =
        11 * ((2 * k + 1 : ℕ) : ℝ) / (25 * 2 ^ (D + 1)) := fun _ => rfl
    rw [← half_eq D i] at h1
    rw [← half_eq' D i] at h2
    rw [← half_eq D j] at h3
    rw [← half_eq' D j] at h4
    have e1 : ((2 * i + 1 : ℕ) : ℝ) = ((2 * i + 1 : ℕ) : ℝ) := rfl
    rcases le_total q (11 * ((2 * i + 1 : ℕ) : ℝ) / (25 * 2 ^ (D + 1))) with hq | hq <;>
    rcases le_total s (11 * ((2 * j + 1 : ℕ) : ℝ) / (25 * 2 ^ (D + 1))) with hs | hs
    · exact ih00 _ _ _ g00 q s h1 hq h3 hs
    · exact ih01 _ _ _ g01 q s h1 hq hs h4
    · exact ih10 _ _ _ g10 q s hq h2 h3 hs
    · exact ih11 _ _ _ g11 q s hq h2 hs h4

def tL : CTree := .leaf false
def tR : CTree := .leaf true
def tN (a b c d : CTree) : CTree := .node a b c d

def bigT : CTree :=
    (tN (tN (tN tL tL tL tL) (tN tL (tN tL tL tL tL) tL tL) (tN tL tL (tN tL tL tL tL) tL) (tN tL (tN
    tL tL tL (tN tL tR tR tR)) (tN tL tL tL (tN tL tR tR tR)) (tN (tN tL tR tR tR) (tN tR tR tR tR) (
    tN tR tR tR tR) (tN tR tR tR tR)))) (tN (tN (tN tL tL tL tL) (tN tL (tN tL tL tL tL) tL (tN tL tR
    tR tR)) (tN tL tL tL (tN tL tR tR tR)) (tN (tN tL tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN
    tR tR tR tR))) (tN (tN (tN tL (tN tL (tN tL tR tR tR) tR tR) (tN tL tR tR tR) (tN tR tR tR tR)) (
    tN (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR) (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR) (tN
    tR tR tR tR) (tN tR tR tR tR)) (tN tR tR tR tR) (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR)) (tN
    (tN (tN (tN tR tR tR tR) (tN tR (tN tR tR tR tR) tR tR) tR (tN tR tR tR tR)) (tN (tN (tN tR tR tR
    tR) (tN tR tR tR tR) tR tR) (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR)) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR
    ) (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN (tN (tN
    tR tR tR tR) (tN tR tR tR tR) tR tR) (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR) tR tR) (tN (tN
    (tN tR tR tR tR) (tN tR tR tR tR) tR tR) (tN (tN tR tR tR tR) (tN tR tR tR tR) tR tR) tR (tN tR tR
    tR tR)) (tN tR tR tR tR) (tN tR tR tR tR)) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR
    ) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR) (tN tR tR tR tR))) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR
    tR)) (tN (tN tR tR tR tR) (tN tR (tN tR tR tR tR) tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (tN
    (tN (tN tL tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN
    tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR
    tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (
    tN (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR)
    (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR
    )))) (tN (tN (tN tL tL tL tL) (tN tL tL tL (tN tL tR tR tR)) (tN tL tL (tN tL tL tL tL) (tN tL tR
    tR tR)) (tN (tN tL tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (tN (tN (tN tL
    tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR
    ) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (tN (tN (tN
    tL (tN tL tR tR tR) (tN tL tR (tN tL tR tR tR) tR) (tN tR tR tR tR)) (tN tR tR tR tR) (tN (tN (tN
    tR tR tR tR) tR (tN tR tR tR tR) tR) (tN tR tR tR tR) (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR
    ) (tN tR tR tR tR)) (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR)) (tN (tN tR tR tR tR) (tN tR tR
    tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN (tN (tN tR tR tR tR) tR (tN tR tR (tN tR tR tR
    tR) tR) (tN tR tR tR tR)) (tN tR tR tR tR) (tN (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR) (tN tR
    tR tR tR) (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR) (tN tR tR tR tR)) (tN tR tR tR tR)) (tN (
    tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN (tN (tN tR tR tR tR)
    tR (tN tR tR tR tR) tR) (tN tR tR tR tR) (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR) (tN tR tR tR
    tR)) (tN tR tR tR tR) (tN (tN (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR) tR (tN (tN tR tR tR tR
    ) tR (tN tR tR tR tR) tR) tR) (tN tR tR tR tR) (tN (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR) tR
    (tN (tN tR tR tR tR) tR (tN tR tR tR tR) tR) (tN tR tR tR tR)) (tN tR tR tR tR)) (tN tR tR tR tR
    )) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (tN (tN tR tR tR tR
    ) (tN tR tR tR tR) (tN tR tR (tN tR tR tR tR) tR) (tN tR tR tR tR))) (tN (tN (tN tR tR tR tR) (tN
    tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR
    tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (
    tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)))) (tN (tN (tN (tN tR tR tR
    tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN
    tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR
    tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (tN (tN (tN tR tR
    tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR)
    (tN tR tR tR tR) (tN tR tR (tN tR tR tR tR) (tN tR tR tR tR))) (tN (tN tR tR tR tR) (tN tR tR tR
    tR) (tN tR tR tR (tN tR tR tR tR)) (tN tR (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (
    tN (tN tR (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR
    ) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)))) (tN (tN (tN
    tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR
    (tN tR tR tR tR)) (tN tR tR tR tR) (tN tR (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))) (
    tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR (tN tR tR tR tR) tR (tN tR tR tR tR
    ))) (tN (tN tR (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR
    tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)
    (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)))) (tN
    (tN (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR
    ) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR
    ))) (tN (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR
    tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN
    tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR
    tR))) (tN (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR
    tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR)
    (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR
    tR tR tR))) (tN (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN
    tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR
    tR) (tN tR tR tR tR) (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR (tN tR tR tR tR)) (tN tR
    tR tR (tN tR tR tR tR)) (tN (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR) (tN tR tR tR tR))
    )))))

theorem bigT_ok : treeChk bigT 0 0 0 = true := by decide +kernel

end GBx_ARC

open GBx_ARC in
theorem solution (q s : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 11 / 25) (hs : 0 ≤ s) (hs' : s ≤ 11 / 25) :
    q * Real.log q + s * Real.log s - (1 - q + s) * Real.log (1 - q) - (1 + q - s) * Real.log (1 - s) -
      2 * ((q + s) * Real.log (q + s)) ≤ Real.log 2 := by
  have := tree_sound bigT 0 0 0 bigT_ok q s (by simpa using hq) (by norm_num; linarith)
    (by simpa using hs) (by norm_num; linarith)
  simpa [phi] using this
