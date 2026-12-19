-- Prove2me | solution 1 for Gram.Optimal.reference_dual
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:22:50.894937+00:00
-- url     : https://prove2.me/submissions/03b57dd3-6878-4a6b-814d-d5c057aada1d

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel

open Finset Gram

private lemma pow_jensen_elem {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    ∀ k : ℕ, 1 ≤ k → m ^ k + (k : ℝ) * m ^ (k - 1) * (x - m) ≤ x ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hprev ⊢
      have hsq : 0 ≤ (x - m) * (x ^ (k + 1) - m ^ (k + 1)) := by
        rcases le_or_gt m x with h | h
        · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hm h _))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (pow_le_pow_left₀ hx h.le _))
      have hmul : m * (m ^ (k + 1) + ((k : ℝ) + 1) * m ^ k * (x - m)) ≤ m * x ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hprev hm
      have hxpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by rw [pow_succ']
      have hmpow : m ^ (k + 1 + 1) = m * m ^ (k + 1) := by rw [pow_succ']
      have hmpow2 : m ^ (k + 1) = m * m ^ k := by rw [pow_succ']
      have heq1 : m * (m ^ (k + 1) + ((k : ℝ) + 1) * m ^ k * (x - m)) =
          m ^ (k + 1 + 1) + ((k : ℝ) + 1) * m ^ (k + 1) * (x - m) := by
        rw [hmpow, hmpow2]; ring
      have heq2 : x ^ (k + 1 + 1) - m * x ^ (k + 1) - m ^ (k + 1) * (x - m) =
          (x - m) * (x ^ (k + 1) - m ^ (k + 1)) := by
        rw [hxpow]; ring
      linarith

private lemma sum_pow_ge_pow_sum {T : Type} [Fintype T] {q f : T → ℝ}
    (hq : ∀ t, 0 ≤ q t) (hsum : ∑ t, q t = 1) (hf : ∀ t, 0 ≤ f t) {k : ℕ} (hk : 1 ≤ k) :
    (∑ t, q t * f t) ^ k ≤ ∑ t, q t * f t ^ k := by
  set m := ∑ t, q t * f t
  have hm : 0 ≤ m := sum_nonneg (fun t _ => mul_nonneg (hq t) (hf t))
  have hpt : ∀ t : T, q t * (m ^ k + (k : ℝ) * m ^ (k - 1) * (f t - m)) ≤ q t * f t ^ k := fun t =>
    mul_le_mul_of_nonneg_left (pow_jensen_elem (hf t) hm k hk) (hq t)
  have hle := sum_le_sum (fun t (_ : t ∈ univ) => hpt t)
  have hlhs : ∑ t : T, q t * (m ^ k + (k : ℝ) * m ^ (k - 1) * (f t - m)) = m ^ k := by
    have : ∀ t : T, q t * (m ^ k + (k : ℝ) * m ^ (k - 1) * (f t - m)) =
        q t * m ^ k + ((k : ℝ) * m ^ (k - 1)) * (q t * f t) - ((k : ℝ) * m ^ (k - 1) * m) * q t := by
      intro t; ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hsum]
    change 1 * m ^ k + (k : ℝ) * m ^ (k - 1) * m - (k : ℝ) * m ^ (k - 1) * m * 1 = m ^ k
    ring
  linarith

private lemma cs_finset {ι : Type} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, u i * v i) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) := by
  have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (u i * v j - u j * v i) ^ 2 :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i : ι, ∑ j : ι, (u i * v j - u j * v i) ^ 2 =
      2 * ((∑ i, u i ^ 2) * (∑ j, v j ^ 2) - (∑ i, u i * v i) ^ 2) := by
    have hpt : ∀ i j : ι, (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2 - 2 * ((u i * v i) * (u j * v j)) := by
      intro i j; ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
    ring
  linarith

theorem _root_.solution {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    {k : ℕ} {l b : I → ℝ} {L : ℝ} {q : T → ℝ} {Y : T → I → ℝ}
    (hk : 2 ≤ k) (h : Gram.Optimal k l b L q Y) {w : S → ℝ} {Z : S → I → ℝ} (R : Gram.Ref k w Z) :
    L = (Gram.obj k w Z b)⁻¹ ∧ ∀ y : I → ℝ, Gram.dot l y = 1 → Gram.obj k w Z b ≤ Gram.obj k w Z y := by
  rcases h with ⟨hb, hdot, hc, hfits, _, _⟩
  -- Key identity: for any a ≥ 0, ∑ t, q t * rad a (Y t) ^ k = L * ∑ s, w s * (∑ i, b i * a i * Z s i ^ 2) ^ k
  have hkey : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∑ t, q t * rad a (Y t) ^ k = L * ∑ s, w s * (∑ i, b i * a i * Z s i ^ 2) ^ k := by
    intro a ha
    have hswap : ∑ t : T, q t * ∑ s : S, w s * dot (Z s) (fun i => Real.sqrt (a i) * Y t i) ^ (2 * k) =
        ∑ s : S, w s * ∑ t : T, q t * dot (Y t) (fun i => Real.sqrt (a i) * Z s i) ^ (2 * k) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun s _ => sum_congr rfl (fun t _ => ?_))
      have hdot_eq : dot (Z s) (fun i => Real.sqrt (a i) * Y t i) =
          dot (Y t) (fun i => Real.sqrt (a i) * Z s i) := by
        unfold dot
        refine sum_congr rfl (fun i _ => by ring)
      rw [hdot_eq]; ring
    have hlhs : ∑ t : T, q t * ∑ s : S, w s * dot (Z s) (fun i => Real.sqrt (a i) * Y t i) ^ (2 * k) =
        ∑ t : T, q t * rad a (Y t) ^ k := by
      refine sum_congr rfl (fun t _ => ?_)
      congr 1
      have hR := R.poly (fun i => Real.sqrt (a i) * Y t i)
      unfold form at hR
      rw [hR]
      congr 1
      unfold rad
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, Real.sq_sqrt (ha i)]
    have hrhs : ∑ s : S, w s * ∑ t : T, q t * dot (Y t) (fun i => Real.sqrt (a i) * Z s i) ^ (2 * k) =
        L * ∑ s : S, w s * (∑ i, b i * a i * Z s i ^ 2) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      have hC := hc.polynomial (fun i => Real.sqrt (a i) * Z s i)
      unfold form at hC
      rw [hC]
      have hrad : rad b (fun i => Real.sqrt (a i) * Z s i) = ∑ i, b i * a i * Z s i ^ 2 := by
        unfold rad
        refine sum_congr rfl (fun i _ => ?_)
        rw [mul_pow, Real.sq_sqrt (ha i)]; ring
      rw [hrad]; ring
    linarith
  have hobj_b_eq : L * obj k w Z b = 1 := by
    have h1 := hkey b hb
    have hrad1 : ∑ t, q t * rad b (Y t) ^ k = 1 := by
      simp_rw [hc.level, one_pow, mul_one, hc.mass]
    have hquad : ∑ s, w s * (∑ i, b i * b i * Z s i ^ 2) ^ k = obj k w Z b := by
      unfold obj quad
      refine sum_congr rfl (fun s _ => ?_)
      congr 2
      refine sum_congr rfl (fun i _ => by ring)
    rw [hrad1, hquad] at h1
    exact h1.symm
  have hL_eq : L = (obj k w Z b)⁻¹ := by
    have hne : obj k w Z b ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hobj_b_eq; norm_num at hobj_b_eq
    exact eq_inv_of_mul_eq_one_left hobj_b_eq
  refine ⟨hL_eq, fun y hy => ?_⟩
  -- For any y with dot l y = 1, apply hkey to a i = |y i|
  have hsum_Y2 : ∀ i : I, ∑ t, q t * Y t i ^ 2 = l i := by
    intro i
    classical
    let e : I → ℝ := fun j => if j = i then 1 else 0
    have hf := hfits.2.2 e
    unfold form dot rad at hf
    have h1 : ∑ t : T, q t * (∑ j : I, Y t j * e j) ^ 2 = ∑ t : T, q t * Y t i ^ 2 := by
      refine sum_congr rfl (fun t _ => ?_)
      congr 1
      simp [e]
    have h2 : ∑ j : I, l j * e j ^ 2 = l i := by
      simp [e]
    linarith
  have hl_nonneg : ∀ i : I, 0 ≤ l i := by
    intro i
    rw [← hsum_Y2 i]
    exact sum_nonneg (fun t _ => mul_nonneg (hc.weights t) (sq_nonneg _))
  have h1_le_lhs : 1 ≤ ∑ t, q t * rad (fun i => |y i|) (Y t) ^ k := by
    have hrad_nonneg : ∀ t : T, 0 ≤ rad (fun i => |y i|) (Y t) := fun t =>
      sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hjensen := sum_pow_ge_pow_sum hc.weights hc.mass hrad_nonneg (by omega : 1 ≤ k)
    have hmean : ∑ t, q t * rad (fun i => |y i|) (Y t) = ∑ i, l i * |y i| := by
      unfold rad
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← hsum_Y2 i, sum_mul]
      refine sum_congr rfl (fun t _ => by ring)
    have hge1 : 1 ≤ ∑ i, l i * |y i| := by
      rw [← hy]
      unfold dot
      refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_abs_self (y i)) (hl_nonneg i))
    have hpow1 : 1 ≤ (∑ i, l i * |y i|) ^ k := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hge1 k
    rw [hmean] at hjensen
    linarith
  -- Upper bound on RHS via two Cauchy-Schwarz applications
  have hcs_i : ∀ s : S, (∑ i, b i * |y i| * Z s i ^ 2) ^ 2 ≤ quad b (Z s) * quad y (Z s) := by
    intro s
    have h := cs_finset (fun i => b i * Z s i) (fun i => |y i| * Z s i)
    have h1 : ∑ i, (b i * Z s i) * (|y i| * Z s i) = ∑ i, b i * |y i| * Z s i ^ 2 :=
      sum_congr rfl (fun i _ => by ring)
    have h2 : ∑ i, (b i * Z s i) ^ 2 = quad b (Z s) := by
      unfold quad; exact sum_congr rfl (fun i _ => by ring)
    have h3 : ∑ i, (|y i| * Z s i) ^ 2 = quad y (Z s) := by
      unfold quad
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, sq_abs]
    rw [h1, h2, h3] at h
    exact h
  have hquad_nonneg : ∀ (a : I → ℝ) (s : S), 0 ≤ quad a (Z s) := fun a s =>
    sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcs_i_sqrt : ∀ s : S, ∑ i, b i * |y i| * Z s i ^ 2 ≤
      Real.sqrt (quad b (Z s)) * Real.sqrt (quad y (Z s)) := by
    intro s
    have h1 : 0 ≤ ∑ i, b i * |y i| * Z s i ^ 2 :=
      sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hb i) (abs_nonneg _)) (sq_nonneg _))
    have h2 : 0 ≤ Real.sqrt (quad b (Z s)) * Real.sqrt (quad y (Z s)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (∑ i, b i * |y i| * Z s i ^ 2) ^ 2 ≤
        (Real.sqrt (quad b (Z s)) * Real.sqrt (quad y (Z s))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hquad_nonneg b s), Real.sq_sqrt (hquad_nonneg y s)]
      exact hcs_i s
    nlinarith
  have hsum_le : ∑ s, w s * (∑ i, b i * |y i| * Z s i ^ 2) ^ k ≤
      ∑ s, (Real.sqrt (w s) * Real.sqrt (quad b (Z s)) ^ k) *
           (Real.sqrt (w s) * Real.sqrt (quad y (Z s)) ^ k) := by
    refine sum_le_sum (fun s _ => ?_)
    have h1 : 0 ≤ ∑ i, b i * |y i| * Z s i ^ 2 :=
      sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hb i) (abs_nonneg _)) (sq_nonneg _))
    have hpow := pow_le_pow_left₀ h1 (hcs_i_sqrt s) k
    have hmul := mul_le_mul_of_nonneg_left hpow (R.weights s)
    calc w s * (∑ i, b i * |y i| * Z s i ^ 2) ^ k
        ≤ w s * (Real.sqrt (quad b (Z s)) * Real.sqrt (quad y (Z s))) ^ k := hmul
      _ = (Real.sqrt (w s) * Real.sqrt (quad b (Z s)) ^ k) *
          (Real.sqrt (w s) * Real.sqrt (quad y (Z s)) ^ k) := by
          rw [mul_pow]
          have hws : Real.sqrt (w s) * Real.sqrt (w s) = w s := Real.mul_self_sqrt (R.weights s)
          calc w s * (Real.sqrt (quad b (Z s)) ^ k * Real.sqrt (quad y (Z s)) ^ k)
              = (Real.sqrt (w s) * Real.sqrt (w s)) * (Real.sqrt (quad b (Z s)) ^ k * Real.sqrt (quad y (Z s)) ^ k) := by rw [hws]
            _ = _ := by ring
  have hcs_s := cs_finset
    (fun s => Real.sqrt (w s) * Real.sqrt (quad b (Z s)) ^ k)
    (fun s => Real.sqrt (w s) * Real.sqrt (quad y (Z s)) ^ k)
  have hsq_b : ∑ s, (Real.sqrt (w s) * Real.sqrt (quad b (Z s)) ^ k) ^ 2 = obj k w Z b := by
    unfold obj
    refine sum_congr rfl (fun s _ => ?_)
    rw [mul_pow, Real.sq_sqrt (R.weights s), ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (hquad_nonneg b s)]
  have hsq_y : ∑ s, (Real.sqrt (w s) * Real.sqrt (quad y (Z s)) ^ k) ^ 2 = obj k w Z y := by
    unfold obj
    refine sum_congr rfl (fun s _ => ?_)
    rw [mul_pow, Real.sq_sqrt (R.weights s), ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (hquad_nonneg y s)]
  rw [hsq_b, hsq_y] at hcs_s
  have hkey_abs := hkey (fun i => |y i|) (fun i => abs_nonneg _)
  have h1_le_rhs : 1 ≤ L * ∑ s, w s * (∑ i, b i * |y i| * Z s i ^ 2) ^ k := by linarith
  have hnonneg_sum : 0 ≤ ∑ s, w s * (∑ i, b i * |y i| * Z s i ^ 2) ^ k :=
    sum_nonneg (fun s _ => mul_nonneg (R.weights s) (pow_nonneg
      (sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hb i) (abs_nonneg _)) (sq_nonneg _))) k))
  have hobj_b_pos : 0 < obj k w Z b := by
    have : 0 < L := hc.positive
    nlinarith
  have hbound : obj k w Z b ≤ ∑ s, (Real.sqrt (w s) * Real.sqrt (quad b (Z s)) ^ k) *
      (Real.sqrt (w s) * Real.sqrt (quad y (Z s)) ^ k) := by
    have h1 : obj k w Z b ≤ ∑ s, w s * (∑ i, b i * |y i| * Z s i ^ 2) ^ k := by
      have : L * obj k w Z b ≤ L * ∑ s, w s * (∑ i, b i * |y i| * Z s i ^ 2) ^ k := by linarith
      exact le_of_mul_le_mul_left this hc.positive
    linarith
  have hsq_bound : (obj k w Z b) ^ 2 ≤ obj k w Z b * obj k w Z y := by
    have h1 : (obj k w Z b) ^ 2 ≤
        (∑ s, (Real.sqrt (w s) * Real.sqrt (quad b (Z s)) ^ k) *
              (Real.sqrt (w s) * Real.sqrt (quad y (Z s)) ^ k)) ^ 2 := by
      nlinarith
    linarith
  nlinarith
