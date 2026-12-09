-- Prove2me | solution 1 for Helfgott.err933New_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T07:33:08.803991+00:00
-- url     : https://prove2.me/submissions/655646df-3b5d-48c1-bc90-e5db4ebbded8

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError

open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott


/-- Taylor lower bound `∑_{i<n} xⁱ/i! ≤ eˣ`. -/
theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem exp_split_ge (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge k) (exp_ge_taylor hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le

theorem log_le_of_le_exp {x c : ℝ} (hx : 0 < x) (h : x ≤ Real.exp c) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).2 h

theorem log1400_le : Real.log 1400 ≤ 7.2443 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 7 (u := 0.2443) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_107644_le : Real.log 1.07644e8 ≤ 18.4944 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.4944) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_104344_le : Real.log 1.04344e8 ≤ 18.4633 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.4633) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log125_le : Real.log 1.25 ≤ 0.22315 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 0 (u := 0.22315) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log34_le : Real.log (3 / 4) ≤ -0.2876 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := Real.exp_bound' (x := 0.2876) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  norm_num; linarith

theorem neg_log0355_le : -Real.log 0.355 ≤ 1.0357 := by
  rw [← Real.log_inv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 1 (u := 0.0357) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log22_le : Real.log 22 ≤ 3.0911 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 3 (u := 0.0911) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log1375_le : Real.log 13.75 ≤ 2.6211 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 2 (u := 0.6211) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log300001_le : Real.log 300001 ≤ 12.62 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log512_le : Real.log 512 ≤ 6.2384 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 6 (u := 0.2384) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_ratio_23_ge : 1.4696 ≤ Real.log (10 / 2.3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.7348) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.4696 = Real.exp 0.7348 * Real.exp 0.7348 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.7348
  nlinarith

theorem log_ratio_3_ge : 1.2039 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.60195) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.2039 = Real.exp 0.60195 * Real.exp 0.60195 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.60195
  nlinarith

theorem exp_c_le : Real.exp (-(0.1598 * (1000 / 3))) ≤ 7.3551e-24 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h := exp_split_ge 53 (u := 0.2666666) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine le_trans ?_ (h.trans (Real.exp_le_exp.2 (by norm_num)))
  norm_num

/-- `t e^{-ct}` is decreasing for `t ≥ 1/c`. -/
theorem mul_exp_anti {c t₀ t : ℝ} (hc : 0 < c) (ht₀ : 1 ≤ c * t₀) (ht : t₀ ≤ t) :
    t * Real.exp (-(c * t)) ≤ t₀ * Real.exp (-(c * t₀)) := by
  have ht₀0 : 0 < t₀ := by
    by_contra h; push Not at h; nlinarith
  have h1 : Real.exp (-(c * t)) = Real.exp (-(c * t₀)) * Real.exp (-(c * (t - t₀))) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 + c * (t - t₀) ≤ Real.exp (c * (t - t₀)) := by
    have := Real.add_one_le_exp (c * (t - t₀)); linarith
  have h3 : t ≤ t₀ * (1 + c * (t - t₀)) := by nlinarith
  rw [h1]
  have hE : 0 < Real.exp (-(c * t₀)) := Real.exp_pos _
  have h4 : t * Real.exp (-(c * (t - t₀))) ≤ t₀ := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc t ≤ t₀ * (1 + c * (t - t₀)) := h3
      _ ≤ t₀ * Real.exp (c * (t - t₀)) := mul_le_mul_of_nonneg_left h2 ht₀0.le
  calc t * (Real.exp (-(c * t₀)) * Real.exp (-(c * (t - t₀))))
      = Real.exp (-(c * t₀)) * (t * Real.exp (-(c * (t - t₀)))) := by ring
    _ ≤ Real.exp (-(c * t₀)) * t₀ := mul_le_mul_of_nonneg_left h4 hE.le
    _ = t₀ * Real.exp (-(c * t₀)) := by ring

theorem exp_neg74_le : Real.exp (-74) ≤ 1e-32 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := exp_nat_ge 74
  norm_num at this ⊢; linarith


theorem log_BP_eq (N : ℕ) [NeZero N] (T : ℝ) :
    Real.log (BP N T / 0.355) = Real.log 1400 + 9 * Real.log N + Real.log (N + 1) +
      Real.log (|T| + 22) + 10 * Real.log (1.25 * (|T| + 11)) - Real.log 0.355 := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold BP
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by positivity)]
  push_cast; ring

/-- `log(B'_T/0.355) ≤ 213.4` for `T ∈ [0, 10⁸/q + 3.48]`, `2 ≤ q ≤ 3·10⁵`. -/
theorem logBP_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1e8 / q + 3.48) :
    Real.log (BP q T / 0.355) ≤ 213.4 := by
  have hq0 : (0:ℝ) < q := by
    have : (0:ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  rw [log_BP_eq, abs_of_nonneg hT0]
  have e1b : T + 22 ≤ (1e8 + 25.48 * q) / q := by
    have h0 : (1e8 : ℝ) / q + 3.48 + 22 = (1e8 + 25.48 * q) / q := by field_simp; ring
    linarith [hT]
  have e2 : 1.25 * (T + 11) ≤ 1.25 * ((1e8 + 14.48 * q) / q) := by
    have : T + 11 ≤ (1e8 + 14.48 * q) / q := by
      have h0 : (1e8 : ℝ) / q + 3.48 + 11 = (1e8 + 14.48 * q) / q := by field_simp; ring
      calc T + 11 ≤ 1e8 / q + 3.48 + 11 := by linarith
        _ = (1e8 + 14.48 * q) / q := h0
    nlinarith
  have hTpos : (0:ℝ) < T + 22 := by linarith
  have h2pos : (0:ℝ) < (1e8 + 25.48 * q) / q := by positivity
  -- bound each log term
  have hA : Real.log (T + 22) ≤ Real.log (1e8 + 25.48 * q) - Real.log q := by
    have hr : Real.log ((1e8 + 25.48 * q) / q) = Real.log (1e8 + 25.48 * q) - Real.log q :=
      Real.log_div (by positivity) hq0.ne'
    calc Real.log (T + 22) ≤ Real.log ((1e8 + 25.48 * q) / q) := Real.log_le_log hTpos e1b
      _ = Real.log (1e8 + 25.48 * q) - Real.log q := hr
  have hB : Real.log (1.25 * (T + 11)) ≤
      Real.log 1.25 + Real.log (1e8 + 14.48 * q) - Real.log q := by
    have hpos : (0:ℝ) < 1.25 * (T + 11) := by positivity
    have hr : Real.log (1.25 * ((1e8 + 14.48 * q) / q))
        = Real.log 1.25 + Real.log (1e8 + 14.48 * q) - Real.log q := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hq0.ne']
      ring
    calc Real.log (1.25 * (T + 11)) ≤ Real.log (1.25 * ((1e8 + 14.48 * q) / q)) :=
          Real.log_le_log hpos e2
      _ = Real.log 1.25 + Real.log (1e8 + 14.48 * q) - Real.log q := hr
  have h1 : Real.log (q + 1) - 2 * Real.log q ≤ -0.2876 := by
    have e : Real.log (q + 1) - 2 * Real.log q = Real.log ((q + 1) / q ^ 2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [e]
    have h34 : ((q:ℝ) + 1) / q ^ 2 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    exact (Real.log_le_log (by positivity) h34).trans log34_le
  have h2 : Real.log (1e8 + 25.48 * q) ≤ 18.4944 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log_107644_le
  have h3 : Real.log (1e8 + 14.48 * q) ≤ 18.4633 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log_104344_le
  have := log1400_le
  have := log125_le
  have := neg_log0355_le
  have := hA
  have := hB
  linarith

theorem ZL_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) : ZL q (1e8 / q) ≤ 145.21 := by
  unfold ZL
  have hT0 : (0:ℝ) ≤ 1e8 / q + 3.48 := by positivity
  have h := logBP_le hq2 hq3 hT0 (by linarith)
  have hl := log_ratio_23_ge
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem Z3_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) : Z3 q (1e8 / q) ≤ 177.26 := by
  unfold Z3
  have hT0 : (0:ℝ) ≤ 1e8 / q := by positivity
  have hT : (1e8 : ℝ) / q ≤ 1e8 / q + 3.48 := by linarith
  have h := logBP_le hq2 hq3 hT0 hT
  have hl := log_ratio_3_ge
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem one_le_BP {N : ℕ} [NeZero N] (T : ℝ) : 1400 ≤ BP N T := by
  have hN1 : (1:ℝ) ≤ N := by
    have : (1:ℕ) ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  have hp : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (10 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
  unfold BP
  have h1 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by nlinarith
  have h2 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) := by nlinarith [abs_nonneg T]
  have h3 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ (10 : ℝ) := by
    nlinarith
  nlinarith

theorem log_BP_pos (N : ℕ) [NeZero N] (c : ℝ) : 0 < Real.log (BP N c / 0.355) := by
  apply Real.log_pos
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.355)]
  have := one_le_BP (N := N) c
  nlinarith

theorem Z3_nonneg (N : ℕ) [NeZero N] (T0 : ℝ) : 0 ≤ Z3 N T0 := by
  unfold Z3
  have hl : 0 < Real.log (10 / 3) := by
    apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; norm_num
  exact div_nonneg (log_BP_pos N T0).le hl.le

theorem c3_nonneg {T0 : ℝ} (h : 0 < T0) : 0 ≤ c3 T0 := by
  unfold c3
  have hl : 0 < Real.log (10 / 3) := by
    apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; norm_num
  exact div_nonneg (div_nonneg (by norm_num) h.le) hl.le

theorem EB_nonneg {T0 : ℝ} (h : 0 ≤ T0) : 0 ≤ EB T0 := by unfold EB; positivity

theorem EA_nonneg (T0 δ : ℝ) : 0 ≤ EA T0 δ := by unfold EA; split_ifs <;> positivity

theorem thetaD_pos (δ : ℝ) : 0 < thetaD δ := by unfold thetaD; positivity

theorem DN_nonneg (N : ℕ) [NeZero N] : 0 ≤ DN N := by
  unfold DN
  apply Real.log_nonneg
  have hN1 : (1:ℝ) ≤ N := by
    have : (1:ℕ) ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem rhoA_lt_one (δ : ℝ) : rhoA δ < 1 := by
  have h0 : rhoA δ = Real.exp (-(1.93 * 4.4 / (π * (|δ| + 1)))) := rfl
  rw [h0]
  have h1 : Real.exp (-(1.93 * 4.4 / (π * (|δ| + 1)))) < Real.exp 0 := by
    apply Real.exp_lt_exp.2
    have hpos : 0 < 1.93 * 4.4 / (π * (|δ| + 1)) := by positivity
    linarith
  simpa using h1

theorem inv_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) : 1 / (1 - Real.exp (-a)) ≤ 1 + 1 / a := by
  have h1 : Real.exp (-a) ≤ 1 / (1 + a) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp a])
  have h2 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
    have : 1 - 1 / (1 + a) = a / (1 + a) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-a)) ≤ 1 / (a / (1 + a)) :=
        one_div_le_one_div_of_le (by positivity) h2
    _ = 1 + 1 / a := by field_simp; ring

theorem le_mul_exp_sub {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : b ≤ a * Real.exp ((b - a) / a) := by
  have := Real.add_one_le_exp ((b - a) / a)
  have e : a * ((b - a) / a + 1) = b := by field_simp; ring
  nlinarith

theorem gauss_sq_anti {u u' : ℝ} (hu : 10 ≤ u) (huu : u ≤ u') :
    u' ^ 2 * Real.exp (-0.1065 * u' ^ 2) ≤ u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
  have h1 : u' ^ 2 ≤ u ^ 2 * Real.exp ((u' ^ 2 - u ^ 2) / u ^ 2) :=
    le_mul_exp_sub (by positivity) (by nlinarith)
  have h2 : (u' ^ 2 - u ^ 2) / u ^ 2 ≤ 0.1065 * (u' ^ 2 - u ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    have hu2 : 100 ≤ u ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu2 hd]
  calc u' ^ 2 * Real.exp (-0.1065 * u' ^ 2)
      ≤ u ^ 2 * Real.exp (0.1065 * (u' ^ 2 - u ^ 2)) * Real.exp (-0.1065 * u' ^ 2) := by
        gcongr; exact h1.trans (by gcongr)
    _ = u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem rhoB_le : rhoB ≤ 0.5406 := by
  unfold rhoB
  have h := exp_split_ge 0 (u := 0.61512) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

theorem E1b_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) :
    E1b q (1e8 / q) ≤ 3.42e6 / √q := by
  have hq0 : (0:ℝ) < q := by
    have : (0:ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  have hs0 : 0 < √(q:ℝ) := Real.sqrt_pos.2 hq0
  set A := (Jl (1e8 / q) : ℝ) * 3.48 with hA
  have hA1 : A ≤ 1e8 / q + 3.48 := by
    rw [hA]; unfold Jl; push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ 1e8 / q / 3.48 by positivity)
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  have hA2 : A ≤ 1.010467e8 / q := by
    refine hA1.trans ?_
    rw [div_add' _ _ _ hq0.ne', div_le_div_iff_of_pos_right hq0]
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have hpi := Real.pi_lt_d4
  have hsq : ∀ c K : ℝ, 0 ≤ c → 0 < K → 2 * 3.1416 * c * 2 * 1.010467e8 ≤ K ^ 2 →
      √(2 * π * c * (2 * A)) ≤ K / √q := by
    intro c K hc hK h
    have h1 : 2 * π * c * (2 * A) ≤ K ^ 2 / q := by
      calc 2 * π * c * (2 * A) ≤ 2 * 3.1416 * c * (2 * (1.010467e8 / q)) := by gcongr
        _ = (2 * 3.1416 * c * 2 * 1.010467e8) / q := by ring
        _ ≤ K ^ 2 / q := div_le_div_of_nonneg_right h hq0.le
    calc √(2 * π * c * (2 * A)) ≤ √(K ^ 2 / q) := Real.sqrt_le_sqrt h1
      _ = K / √q := by rw [Real.sqrt_div' _ hq0.le, Real.sqrt_sq hK.le]
  have h1 := hsq 0.6647 29053 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hsq 0.1707 14723 (by norm_num) (by norm_num) (by norm_num)
  have hZ := ZL_le hq2 hq3
  have hZ0 : 0 ≤ ZL q (1e8 / q) := by
    unfold ZL
    have hl : 0 < Real.log (10 / 2.3) := by
      apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; norm_num
    exact div_nonneg (log_BP_pos q (1e8 / q + 3.48)).le hl.le
  unfold E1b
  rw [← hA]
  have hX : (1 / 3.48) * √(2 * π * 0.6647 * (2 * A)) + √(2 * π * 0.1707 * (2 * A)) ≤
      23071.6 / √q := by
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1 / 3.48)
    have e : (1 / 3.48) * (29053 / √q) + 14723 / √q = (29053 / 3.48 + 14723) / √q := by
      field_simp
    have h3 : (29053 / 3.48 + 14723 : ℝ) / √q ≤ 23071.6 / √q :=
      div_le_div_of_nonneg_right (by norm_num) hs0.le
    linarith
  have hX0 : 0 ≤ (1 / 3.48) * √(2 * π * 0.6647 * (2 * A)) + √(2 * π * 0.1707 * (2 * A)) := by
    positivity
  calc ZL q (1e8 / q) * ((1 / 3.48) * √(2 * π * 0.6647 * (2 * A)) + √(2 * π * 0.1707 * (2 * A)))
      ≤ 145.21 * (23071.6 / √q) := mul_le_mul hZ hX hX0 (by norm_num)
    _ ≤ 3.42e6 / √q := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hs0.le

theorem E0b_le {q : ℕ} [NeZero q] (hq3 : q ≤ 300000) : E0b q ≤ 15300 := by
  have hq0 : (0:ℝ) < q := by
    have : (0:ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  unfold E0b
  rw [log_BP_eq, abs_zero, zero_add, zero_add, show (1.25 : ℝ) * 11 = 13.75 by norm_num]
  have hl1 : Real.log q ≤ 12.62 := by
    have hl : Real.log 300000 ≤ 12.62 := by
      refine log_le_of_le_exp (by norm_num) ?_
      have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith
    exact (Real.log_le_log hq0 hq3').trans hl
  have hl2 : Real.log (q + 1) ≤ 12.62 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log300001_le
  have := log1400_le
  have := log22_le
  have := log1375_le
  have := neg_log0355_le
  have hl := log_ratio_3_ge
  have hS : Real.log 1400 + 9 * Real.log q + Real.log (q + 1) + Real.log 22 + 10 * Real.log 13.75 -
      Real.log 0.355 ≤ 163.79 := by linarith
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith [log_BP_pos q 0]

theorem Vb_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) {δ : ℝ}
    (hδ : |δ| ≤ 1.2e6 / q) : Vb q δ ≤ 2.1e16 := by
  have hq0 : (0:ℝ) < q := by
    have : (0:ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hd6 : |δ| ≤ 6e5 := hδ.trans (by rw [div_le_iff₀ hq0]; nlinarith)
  have hθ1 : 2 / thetaD δ ≤ 4.2858e6 := by
    unfold thetaD; rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  have hθ2 : 2 / thetaD δ ^ 2 ≤ 9.1838e12 := by
    unfold thetaD; rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    have : (1 + |δ|) ^ 2 ≤ (1 + 6e5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hDN : DN q ≤ 133.48 := by
    unfold DN
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hl1 : Real.log q ≤ 12.62 := by
      have hl : Real.log 300000 ≤ 12.62 := by
        refine log_le_of_le_exp (by norm_num) ?_
        have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
        norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith
      exact (Real.log_le_log hq0 hq3').trans hl
    have hl2 : Real.log (q + 1) ≤ 12.62 :=
      (Real.log_le_log (by positivity) (by linarith)).trans log300001_le
    have := log512_le
    have := neg_log0355_le
    push_cast; linarith
  have hl2 : 2 / Real.log 2 + 4.8 ≤ 7.6855 := by
    have := Real.log_two_gt_d9
    rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith)]; nlinarith
  have hD0 := DN_nonneg q
  have hθ0 := thetaD_pos δ
  unfold Vb
  have hX : (DN q + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2) ≤
      (133.48 + 37) * 4.2858e6 + 2.6 * 9.1838e12 := by gcongr
  have hX0 : 0 ≤ (DN q + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2) := by positivity
  have hl0 : 0 ≤ 2 / Real.log 2 + 4.8 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  calc 112 * (2 / Real.log 2 + 4.8) * ((DN q + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))
      ≤ 112 * 7.6855 * ((133.48 + 37) * 4.2858e6 + 2.6 * 9.1838e12) := by gcongr
    _ ≤ 2.1e16 := by norm_num

theorem E2b_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) {δ : ℝ}
    (hδ : |δ| ≤ 1.2e6 / q) : E2b q (1e8 / q) δ ≤ 2e-18 := by
  have hq0 : (0:ℝ) < q := by
    have : (0:ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  set T0 : ℝ := 1e8 / q with hT0
  have hT1 : 1000 / 3 ≤ T0 := by rw [hT0, le_div_iff₀ hq0]; nlinarith
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_three
  have hEB : EB T0 ≤ 0.892 * (1000 / 3 * 7.3551e-24) := by
    unfold EB
    have hm := mul_exp_anti (c := 0.1598) (t₀ := 1000 / 3) (t := T0) (by norm_num) (by norm_num) hT1
    rw [show -0.1598 * T0 = -(0.1598 * T0) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left exp_c_le (by norm_num)))
      (by norm_num)
  have hEB0 := EB_nonneg (by linarith : (0:ℝ) ≤ T0)
  have hEA : EA T0 δ ≤ 4.13e-30 := by
    unfold EA
    split_ifs with hδ0
    · norm_num
    · have hd : 0 < |δ| := abs_pos.2 hδ0
      have hu : 26.5 ≤ T0 / (π * |δ|) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : π * |δ| ≤ 3.1416 * (1.2e6 / q) := mul_le_mul hpi.le hδ (abs_nonneg _) (by norm_num)
        have h2 : 26.5 * (3.1416 * (1.2e6 / q)) ≤ T0 := by
          rw [hT0, show (26.5 : ℝ) * (3.1416 * (1.2e6 / q)) = (26.5 * 3.1416 * 1.2e6) / q by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hq0.le
        nlinarith
      have hg := gauss_sq_anti (by norm_num : (10:ℝ) ≤ 26.5) hu
      have he : Real.exp (-0.1065 * (26.5:ℝ) ^ 2) ≤ 1e-32 :=
        (Real.exp_le_exp.2 (by norm_num)).trans exp_neg74_le
      calc 0.588 * (T0 / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * (T0 / (π * |δ|)) ^ 2)
          = 0.588 * ((T0 / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * (T0 / (π * |δ|)) ^ 2)) := by ring
        _ ≤ 0.588 * ((26.5:ℝ) ^ 2 * Real.exp (-0.1065 * (26.5:ℝ) ^ 2)) := by gcongr
        _ ≤ 0.588 * ((26.5:ℝ) ^ 2 * 1e-32) := by gcongr
        _ ≤ 4.13e-30 := by norm_num
  have hEA0 := EA_nonneg T0 δ
  have hZ := Z3_le hq2 hq3
  rw [← hT0] at hZ
  have hZ0 := Z3_nonneg q T0
  have hc : c3 T0 ≤ 0.12061 := by
    unfold c3
    have hl := log_ratio_3_ge
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 11 * 4.4 ≤ 0.12061 * (T0 * 1.2039) := by nlinarith
    nlinarith
  have hc0 := c3_nonneg (by linarith : (0:ℝ) < T0)
  have hB := rhoB_le
  have hB1 : 1 / (1 - rhoB) ≤ 2.1768 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hB0 : 0 ≤ 1 / (1 - rhoB) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have hA1 : 1 / (1 - rhoA δ) ≤ 2.22e5 := by
    unfold rhoA
    refine (inv_one_sub_exp_neg_le (by positivity)).trans ?_
    have hd6 : |δ| ≤ 6e5 := hδ.trans (by rw [div_le_iff₀ hq0]; nlinarith)
    rw [one_div_div]
    have : π * (|δ| + 1) / (1.93 * 4.4) ≤ 3.1416 * (6e5 + 1) / (1.93 * 4.4) :=
      div_le_div_of_nonneg_right (mul_le_mul hpi.le (by linarith) (by positivity) (by norm_num))
        (by norm_num)
    have h2 : 3.1416 * (6e5 + 1) / (1.93 * 4.4) ≤ (2.22e5 - 1 : ℝ) := by norm_num
    linarith
  have hA0 : 0 ≤ 1 / (1 - rhoA δ) := by
    have := rhoA_lt_one δ; rw [one_div]; exact inv_nonneg.2 (by linarith)
  unfold E2b
  rw [div_eq_mul_one_div (2 * Z3 q T0) (1 - rhoB), div_eq_mul_one_div (2 * c3 T0) ((1 - rhoB) ^ 2),
    div_eq_mul_one_div (2 * Z3 q T0) (1 - rhoA δ), div_eq_mul_one_div (2 * c3 T0) ((1 - rhoA δ) ^ 2),
    ← one_div_pow, ← one_div_pow]
  have hX : 2 * Z3 q T0 * (1 / (1 - rhoB)) + 2 * c3 T0 * (1 / (1 - rhoB)) ^ 2 ≤
      2 * 177.26 * 2.1768 + 2 * 0.12061 * 2.1768 ^ 2 := by
    have := pow_le_pow_left₀ hB0 hB1 2
    gcongr
  have hY : 2 * Z3 q T0 * (1 / (1 - rhoA δ)) + 2 * c3 T0 * (1 / (1 - rhoA δ)) ^ 2 ≤
      2 * 177.26 * 2.22e5 + 2 * 0.12061 * (2.22e5) ^ 2 := by
    have := pow_le_pow_left₀ hA0 hA1 2
    gcongr
  have hX0 : 0 ≤ 2 * Z3 q T0 * (1 / (1 - rhoB)) + 2 * c3 T0 * (1 / (1 - rhoB)) ^ 2 := by positivity
  have hY0 : 0 ≤ 2 * Z3 q T0 * (1 / (1 - rhoA δ)) + 2 * c3 T0 * (1 / (1 - rhoA δ)) ^ 2 := by
    positivity
  have h1 := mul_le_mul hEB hX hX0 (by norm_num)
  have h2 := mul_le_mul hEA hY hY0 (by norm_num)
  norm_num at h1 h2 ⊢
  linarith

theorem err933New_le {y : ℝ} (hy : 1e25 ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq3 : q ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 1.2e6 / q) :
    err933New q (1e8 / q) δ y ≤ 1e-17 + 4.7e6 / √q / √y := by
  have hq0 : (0:ℝ) < q := by
    have : (0:ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hy0 : 0 < y := by linarith
  have hsy : 3.16e12 ≤ √y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq0 : 0 < √(q:ℝ) := Real.sqrt_pos.2 hq0
  have h2 := E2b_le hq2 hq3 hδ
  have h1 := E1b_le hq2 hq3
  have h0 := E0b_le (q := q) hq3
  have hV := Vb_le hq2 hq3 hδ
  have hpi := Real.pi_gt_three
  unfold err933New
  have t1 : 1.37259 * E1b q (1e8 / q) / √y ≤ 4.7e6 / √q / √y := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc 1.37259 * E1b q (1e8 / q) ≤ 1.37259 * (3.42e6 / √q) := by gcongr
      _ ≤ 4.7e6 / √q := by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hsq0.le
  have t2 : 1.92182 * E0b q / y ≤ 1e-20 := by
    rw [div_le_iff₀ hy0]; nlinarith
  have t3 : 2.74517 * Vb q δ / (2 * π * (y * √y)) ≤ 1e-20 := by
    rw [div_le_iff₀ (by positivity)]
    have hprod : (1e25 : ℝ) * 3.16e12 ≤ y * √y :=
      mul_le_mul hy hsy (by norm_num) hy0.le
    nlinarith [hprod, hV]
  linarith

end Helfgott

open Helfgott in
/-- `err933New(q, 10⁸/q, δ, y) ≤ 10⁻¹⁷ + 4.7·10⁶/(√q √y)` for `y ≥ 10²⁵`, `2 ≤ q ≤ 3·10⁵`, `|δ| ≤ 4·3·10⁵/q`. -/
theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    err933New q (1e8 / q) δ y ≤ 1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y := by
  have hq3 : q ≤ 300000 := by
    have : (q : ℝ) ≤ (300000 : ℝ) := hq
    exact_mod_cast this
  have hd : |δ| ≤ 1.2e6 / q := by
    have h4 : (4 * 300000 : ℝ) = 1.2e6 := by norm_num
    rw [h4] at hδ
    exact hδ
  exact err933New_le hy hq2 hq3 hd
