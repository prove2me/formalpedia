-- Prove2me | solution 1 for ManjiJung2026RS.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T16:54:14.557982+00:00
-- url     : https://prove2.me/submissions/79c6742d-bb2e-4eb8-9c97-7851d7876e30

import Mathlib
import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
set_option autoImplicit false

set_option autoImplicit false

open Polynomial

namespace ManjiJung2026RS

/-! ## Recurrence (1) -/

theorem grs_two_mul (m : ℕ) : grs (2 * m) = grs m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
    rw [hk, grs]
    have h1 : (k + 1) % 2 = 0 := by omega
    have h2 : (k + 1) / 2 = m := by omega
    simp [h1, h2]

theorem grs_two_mul_add_one (m : ℕ) : grs (2 * m + 1) = (-1) ^ m * grs m := by
  rw [grs]
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h2]

theorem wt_two_mul (m : ℕ) : wt (2 * m) = wt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · have := Nat.digits_add 2 (by norm_num) 0 m (by norm_num) (Or.inr hm.ne')
    simp only [zero_add] at this
    simp [wt, this]

theorem wt_two_mul_add_one (m : ℕ) : wt (2 * m + 1) = wt m + 1 := by
  have := Nat.digits_add 2 (by norm_num) 1 m (by norm_num) (Or.inl one_ne_zero)
  rw [wt, add_comm (2 * m) 1, this]
  simp [wt, add_comm]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    abel

/-- The companion polynomial `Q_n = ∑_{j < 2^n} (-1)^j GRS(j) y^{wt(j)}`. -/
noncomputable def Qc (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (2 ^ n), C (((-1) ^ j * grs j : ℤ) : ℝ) * X ^ wt j

theorem P_succ (n : ℕ) : P (n + 1) = P n + X * Qc n := by
  rw [P, pow_succ, mul_comm, sum_range_two_mul, P, Qc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [grs_two_mul, grs_two_mul_add_one, wt_two_mul, wt_two_mul_add_one]
  push_cast
  ring

theorem Qc_succ (n : ℕ) : Qc (n + 1) = P n - X * Qc n := by
  rw [Qc, pow_succ, mul_comm, sum_range_two_mul, P, Qc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [grs_two_mul, grs_two_mul_add_one, wt_two_mul, wt_two_mul_add_one]
  push_cast
  rw [pow_succ, pow_mul]
  ring_nf
  simp
  ring

theorem P_zero : P 0 = 1 := by
  simp [P, grs, wt]

theorem Qc_zero : Qc 0 = 1 := by
  simp [Qc, grs, wt]

theorem P_one : P 1 = 1 + X := by
  rw [P_succ, P_zero, Qc_zero, mul_one]

theorem P_rec (n : ℕ) : P (n + 2) = (1 - X) * P (n + 1) + 2 * X * P n := by
  have h1 := P_succ (n + 1)
  have h2 := Qc_succ n
  have h3 := P_succ n
  rw [h1, h2]
  have : X * Qc n = P (n + 1) - P n := by rw [h3]; ring
  linear_combination (-X) * this

/-! ## `P_n(0) = 1`, Lemma 2 -/

theorem P_eval_zero (n : ℕ) : (P n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P_zero]
    | 1, _ => simp [P_one]
    | n + 2, ih => simp [P_rec, ih (n + 1) (by omega)]

theorem P_ne_zero (n : ℕ) : P n ≠ 0 := by
  intro h
  have := P_eval_zero n
  rw [h, eval_zero] at this
  exact zero_ne_one this

theorem lemma_2 (n : ℕ) (y : ℝ) (hy : y < 0) :
    (P n).eval y = Real.sqrt (-2 * y) ^ n *
      ((Chebyshev.S ℝ n).eval ((1 - y) / Real.sqrt (-2 * y)) -
        Real.sqrt (-2 * y) * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval ((1 - y) / Real.sqrt (-2 * y))) := by
  set t := Real.sqrt (-2 * y) with ht
  set x := (1 - y) / t with hx
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = -2 * y := Real.sq_sqrt (by linarith)
  have htx : t * x = 1 - y := by rw [hx]; field_simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P_zero]
    | 1, _ =>
      simp only [P_one, eval_add, eval_one, eval_X, pow_one, Nat.cast_one, sub_self,
        Chebyshev.S_one, Chebyshev.S_zero]
      nlinarith
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hS : (Chebyshev.S ℝ ((n + 2 : ℕ) : ℤ)).eval x =
          x * (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x - (Chebyshev.S ℝ (n : ℤ)).eval x := by
        have := Chebyshev.S_add_two ℝ (n : ℤ)
        push_cast at this ⊢
        rw [this]; simp
      have hS' : (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x =
          x * (Chebyshev.S ℝ (n : ℤ)).eval x - (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x := by
        have := Chebyshev.S_add_one ℝ (n : ℤ)
        push_cast at this ⊢
        rw [this]; simp
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have e2 : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at h1
      rw [P_rec, eval_add, eval_mul, eval_mul, eval_mul, eval_sub, eval_one, eval_X, eval_ofNat,
        h1, h0, e2, hS, hS']
      have : (2 : ℝ) * y = -t ^ 2 := by linarith
      rw [show (1 : ℝ) - y = t * x from htx.symm, this]
      ring

/-! ## Lemma 3 -/

theorem S_ratio_bounds (x : ℝ) (hx : 2 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    0 < (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x ∧
      (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x < (Chebyshev.S ℝ n).eval x ∧
      (Chebyshev.S ℝ n).eval x ≤ x * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x := by
  induction n, hn using Nat.le_induction with
  | base => simp; linarith
  | succ n hn ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    have hS : (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x =
        x * (Chebyshev.S ℝ (n : ℤ)).eval x - (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x := by
      have := Chebyshev.S_add_one ℝ (n : ℤ)
      push_cast at this ⊢
      rw [this]; simp
    rw [e, hS]
    refine ⟨by linarith, by nlinarith, by linarith⟩

theorem lemma_3 (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : y ≤ L ∨ (R ≤ y ∧ y ≤ 0)) :
    ¬ (P n).IsRoot y := by
  intro hroot
  rw [IsRoot.def] at hroot
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < Real.sqrt 2 := by positivity
  have s1 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have s1' : 1 < Real.sqrt 2 := by nlinarith
  rcases eq_or_lt_of_le (show y ≤ 0 by rcases hy with h | h <;> [ (unfold L at h; linarith); exact h.2 ]) with h0 | hneg
  · rw [h0, P_eval_zero] at hroot; exact one_ne_zero hroot
  rw [lemma_2 n y hneg] at hroot
  set t := Real.sqrt (-2 * y) with ht
  set x := (1 - y) / t with hx
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = -2 * y := Real.sq_sqrt (by linarith)
  have htx : t * x = 1 - y := by rw [hx]; field_simp
  have hcase : (2 + Real.sqrt 2 ≤ t) ∨ (t ≤ 2 - Real.sqrt 2) := by
    rcases hy with h | h
    · left; unfold L at h
      by_contra hc; push Not at hc
      nlinarith
    · right; unfold R at h
      by_contra hc; push Not at hc
      nlinarith
  have hx2 : 2 ≤ x := by
    have : t * x - 2 * t = (t - 2) ^ 2 / 2 - 1 := by rw [htx]; nlinarith
    rcases hcase with h | h <;> nlinarith
  obtain ⟨h0, h1, h2⟩ := S_ratio_bounds x hx2 n hn
  have hz : (Chebyshev.S ℝ n).eval x - t * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x = 0 := by
    rcases mul_eq_zero.mp hroot with h | h
    · exact absurd h (pow_ne_zero _ htpos.ne')
    · exact h
  rcases hcase with h | h
  · have hxt : x < t := by nlinarith
    nlinarith
  · have : t < 1 := by linarith
    nlinarith

/-! ## Lemma 6: positive `y` -/

theorem binet (y a b : ℝ) (hab : a + b = 1 - y) (hab' : a * b = -2 * y) (n : ℕ) :
    (P n).eval y * (a - b) = a ^ (n + 1) * (1 - b) + b ^ (n + 1) * (a - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P_zero]; ring
    | 1, _ =>
      simp only [P_one, eval_add, eval_one, eval_X]
      linear_combination (-(a - b)) * hab + (a - b) * hab'
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have ha : a ^ 2 = (1 - y) * a + 2 * y := by
        have : b = 1 - y - a := by linarith
        subst this; nlinarith
      have hb : b ^ 2 = (1 - y) * b + 2 * y := by
        have : a = 1 - y - b := by linarith
        subst this; nlinarith
      rw [P_rec]
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_ofNat]
      linear_combination (1 - y) * h1 + 2 * y * h0 - (a ^ (n + 1) * (1 - b)) * ha -
        (b ^ (n + 1) * (a - 1)) * hb

/-- The two roots of `r^2 - (1-y) r - 2y` for `y > 0`. -/
theorem roots_pos (y : ℝ) (hy : 0 < y) :
    ∃ a b : ℝ, a + b = 1 - y ∧ a * b = -2 * y ∧ 1 < a ∧ a < 2 ∧ b < 0 := by
  set D := (1 - y) ^ 2 + 8 * y
  have hD : 0 ≤ D := by positivity
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg D
  refine ⟨((1 - y) + Real.sqrt D) / 2, ((1 - y) - Real.sqrt D) / 2, by ring, by nlinarith, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sqrt D - (1 + y))]
  · nlinarith [sq_nonneg (Real.sqrt D - (3 + y))]
  · nlinarith [sq_nonneg (Real.sqrt D - (1 - y))]

theorem lemma_6_odd (n : ℕ) (hn : Odd n) (y : ℝ) (hy : 0 < y) : ¬ (P n).IsRoot y := by
  intro h
  obtain ⟨a, b, h1, h2, ha1, ha2, hb⟩ := roots_pos y hy
  have hB := binet y a b h1 h2 n
  rw [IsRoot.def.mp h, zero_mul] at hB
  have he : Even (n + 1) := hn.add_one
  have : 0 < b ^ (n + 1) := he.pow_pos hb.ne
  have : 0 < a ^ (n + 1) := pow_pos (by linarith) _
  nlinarith

/-- For `1 < ρ < 2` put `y = ρ(ρ-1)/(2-ρ)`; then `P_n(y) = 0` (n even) iff
`2^{n+1} (ρ-1)^{n+2} = ρ^{n+2} (2-ρ)^n`. -/
theorem root_iff_rho (n : ℕ) (hn : Even n) (y ρ u : ℝ) (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (hu : 0 < u)
    (h1 : ρ - u = 1 - y) (h2 : ρ * u = 2 * y) :
    (P n).IsRoot y ↔ 2 ^ (n + 1) * (ρ - 1) ^ (n + 2) = ρ ^ (n + 2) * (2 - ρ) ^ n := by
  have hB := binet y ρ (-u) (by linarith) (by linarith) n
  have hodd : Odd (n + 1) := hn.add_one
  rw [hodd.neg_pow] at hB
  have hu' : u * (2 - ρ) = 2 * (ρ - 1) := by nlinarith
  have hpos : 0 < ρ + u := by linarith
  have h2ρ : 0 < 2 - ρ := by linarith
  have key : (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1) =
      ρ ^ (n + 2) * (2 - ρ) ^ n - 2 ^ (n + 1) * (ρ - 1) ^ (n + 2) := by
    have e1 : (1 + u) * (2 - ρ) = ρ := by linarith
    have e2 : u ^ (n + 1) * (2 - ρ) ^ (n + 1) = 2 ^ (n + 1) * (ρ - 1) ^ (n + 1) := by
      rw [← mul_pow, hu', mul_pow]
    calc (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1)
        = ρ ^ (n + 1) * ((1 + u) * (2 - ρ)) * (2 - ρ) ^ n -
            (u ^ (n + 1) * (2 - ρ) ^ (n + 1)) * (ρ - 1) := by ring
      _ = _ := by rw [e1, e2]; ring
  constructor
  · intro h
    rw [IsRoot.def.mp h, zero_mul] at hB
    have : ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1) = 0 := by linarith
    rw [this, zero_mul] at key
    linarith
  · intro h
    rw [IsRoot.def]
    have hz : ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1) = 0 := by
      have : (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1) = 0 := by
        rw [key]; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ h2ρ.ne')
    have : (P n).eval y * (ρ + u) = 0 := by rw [show ρ + u = ρ - -u by ring, hB]; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith

theorem rho_eq_unique (n : ℕ) (hn : 1 ≤ n) (ρ ρ' : ℝ) (h1 : 1 < ρ) (h2 : ρ < 2) (h1' : 1 < ρ')
    (h2' : ρ' < 2) (e : 2 ^ (n + 1) * (ρ - 1) ^ (n + 2) = ρ ^ (n + 2) * (2 - ρ) ^ n)
    (e' : 2 ^ (n + 1) * (ρ' - 1) ^ (n + 2) = ρ' ^ (n + 2) * (2 - ρ') ^ n) : ρ = ρ' := by
  -- `2^{n+1} (1 - 1/ρ)^{n+2}` increases strictly, `(2-ρ)^n` decreases strictly.
  have form : ∀ r : ℝ, 1 < r → r < 2 →
      (2 ^ (n + 1) * (r - 1) ^ (n + 2) = r ^ (n + 2) * (2 - r) ^ n ↔
        2 ^ (n + 1) * (1 - 1 / r) ^ (n + 2) = (2 - r) ^ n) := by
    intro r hr1 hr2
    have hr : 0 < r := by linarith
    have : (1 - 1 / r) ^ (n + 2) = (r - 1) ^ (n + 2) / r ^ (n + 2) := by
      rw [← div_pow]; congr 1; field_simp
    rw [this]
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  rw [form ρ h1 h2] at e
  rw [form ρ' h1' h2'] at e'
  by_contra hne
  have hn0 : n ≠ 0 := by omega
  have mono : ∀ r r' : ℝ, 1 < r → r < r' → r' < 2 →
      2 ^ (n + 1) * (1 - 1 / r) ^ (n + 2) < 2 ^ (n + 1) * (1 - 1 / r') ^ (n + 2) ∧
        (2 - r') ^ n < (2 - r) ^ n := by
    intro r r' hr hrr' hr'
    constructor
    · apply mul_lt_mul_of_pos_left _ (by positivity)
      apply pow_lt_pow_left₀ _ _ (by omega)
      · have : 1 / r' < 1 / r := one_div_lt_one_div_of_lt (by linarith) hrr'
        linarith
      · have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr
        linarith
    · exact pow_lt_pow_left₀ (by linarith) (by linarith) hn0
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨m1, m2⟩ := mono ρ ρ' h1 h h2'
    linarith
  · obtain ⟨m1, m2⟩ := mono ρ' ρ h1' h h2
    linarith

theorem lemma_6_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    ∃! y : ℝ, 0 < y ∧ (P n).IsRoot y := by
  -- existence: intermediate value theorem in `ρ ∈ (1, 2)`
  set f : ℝ → ℝ := fun ρ => 2 ^ (n + 1) * (ρ - 1) ^ (n + 2) - ρ ^ (n + 2) * (2 - ρ) ^ n
  have hf : ContinuousOn f (Set.Icc 1 2) := by fun_prop
  have hn0 : n ≠ 0 := by omega
  have f1 : f 1 < 0 := by simp [f]
  have f2 : 0 < f 2 := by simp [f, zero_pow hn0]
  obtain ⟨ρ, hρ, hfρ⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hf ⟨f1, f2⟩
  obtain ⟨hρ1, hρ2⟩ := hρ
  have h2ρ : 0 < 2 - ρ := by linarith
  set y := ρ * (ρ - 1) / (2 - ρ) with hy
  set u := 2 * (ρ - 1) / (2 - ρ) with hu
  have hypos : 0 < y := div_pos (mul_pos (by linarith) (by linarith)) h2ρ
  have hupos : 0 < u := div_pos (by linarith) h2ρ
  have e1 : ρ - u = 1 - y := by rw [hy, hu]; field_simp; ring
  have e2 : ρ * u = 2 * y := by rw [hy, hu]; field_simp
  refine ⟨y, ⟨hypos, (root_iff_rho n hn y ρ u hρ1 hρ2 hupos e1 e2).mpr (by simp [f] at hfρ; linarith)⟩,
    ?_⟩
  rintro y' ⟨hy', hr'⟩
  obtain ⟨a, b, h1, h2', ha1, ha2, hb⟩ := roots_pos y' hy'
  have hρ' := (root_iff_rho n hn y' a (-b) ha1 ha2 (by linarith) (by linarith) (by linarith)).mp hr'
  have hρe := (root_iff_rho n hn y ρ u hρ1 hρ2 hupos e1 e2).mp
    ((root_iff_rho n hn y ρ u hρ1 hρ2 hupos e1 e2).mpr (by simp [f] at hfρ; linarith))
  have := rho_eq_unique n (by omega) a ρ ha1 ha2 hρ1 hρ2 hρ' hρe
  subst this
  -- `y'` is determined by `a`: from `a^2 = (1-y') a + 2 y'`
  have ha : a ^ 2 = (1 - y') * a + 2 * y' := by
    have : b = 1 - y' - a := by linarith
    subst this; nlinarith
  have hya : y' * (2 - a) = a * (a - 1) := by linarith
  rw [hy]
  field_simp
  linarith

/-! ## The root at `-1`, the count on `(0, ∞)`, and the final arithmetic -/

theorem P_eval_neg_one_mod4 (m : ℕ) :
    (P (4 * m)).eval (-1) = (-4) ^ m ∧ (P (4 * m + 1)).eval (-1) = 0 ∧
      (P (4 * m + 2)).eval (-1) = -2 * (-4) ^ m ∧ (P (4 * m + 3)).eval (-1) = -4 * (-4) ^ m := by
  have hrec : ∀ k, (P (k + 2)).eval (-1) = 2 * (P (k + 1)).eval (-1) - 2 * (P k).eval (-1) := by
    intro k; rw [P_rec]; simp; ring
  induction m with
  | zero =>
    have h0 : (P 0).eval (-1) = 1 := by simp [P_zero]
    have h1 : (P 1).eval (-1) = 0 := by simp [P_one]
    have h2 := hrec 0; have h3 := hrec 1
    simp only [mul_zero, zero_add, pow_zero] at *
    refine ⟨h0, h1, ?_, ?_⟩ <;> [rw [h2, h1, h0]; rw [h3, h2, h1, h0]] <;> norm_num
  | succ m ih =>
    obtain ⟨a0, a1, a2, a3⟩ := ih
    have e4 : (P (4 * (m + 1))).eval (-1) = (-4) ^ (m + 1) := by
      rw [show 4 * (m + 1) = 4 * m + 2 + 2 by ring, hrec, show 4 * m + 2 + 1 = 4 * m + 3 by ring,
        a3, a2]; ring
    have e5 : (P (4 * (m + 1) + 1)).eval (-1) = 0 := by
      rw [show 4 * (m + 1) + 1 = 4 * m + 3 + 2 by ring, hrec,
        show 4 * m + 3 + 1 = 4 * (m + 1) by ring, e4, a3]; ring
    refine ⟨e4, e5, ?_, ?_⟩
    · rw [show 4 * (m + 1) + 2 = 4 * (m + 1) + 0 + 2 by ring, hrec, e5, e4]; ring
    · rw [show 4 * (m + 1) + 3 = 4 * (m + 1) + 1 + 2 by ring, hrec,
        show 4 * (m + 1) + 1 + 1 = 4 * (m + 1) + 2 by ring, e5]
      rw [show 4 * (m + 1) + 2 = 4 * (m + 1) + 0 + 2 by ring, hrec, e5, e4]; ring

theorem q_int_iff (n : ℕ) : (∃ k : ℤ, q n = k) ↔ n % 4 = 1 := by
  unfold q
  constructor
  · rintro ⟨k, hk⟩
    have h : ((n : ℝ) + 3) = 4 * (k : ℝ) := by linarith [(div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)).mp hk]
    have h' : ((n : ℤ) + 3) = 4 * k := by exact_mod_cast h
    omega
  · intro h
    refine ⟨((n + 3) / 4 : ℕ), ?_⟩
    rw [eq_comm, eq_div_iff (by norm_num : (4 : ℝ) ≠ 0), Int.cast_natCast]
    exact_mod_cast (by omega : (n + 3) / 4 * 4 = n + 3)

theorem root_neg_one_iff (n : ℕ) (_hn : 2 ≤ n) : (P n).IsRoot (-1) ↔ ∃ k : ℤ, q n = k := by
  rw [q_int_iff, IsRoot.def]
  obtain ⟨a0, a1, a2, a3⟩ := P_eval_neg_one_mod4 (n / 4)
  have hne : ((-4 : ℝ)) ^ (n / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  have : n = 4 * (n / 4) + n % 4 := by omega
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    rw [h] at this <;> rw [this] <;> simp only [add_zero, h] at * <;> simp [a0, a1, a2, a3, hne]

theorem qInt_eq (n : ℕ) : qInt n = if n % 4 = 1 then 1 else 0 := by
  unfold qInt
  simp only [q_int_iff]

theorem K_eq (n : ℕ) : K n = ((n : ℤ) + 6) / 4 - 1 := by
  unfold K q
  congr 1
  rw [Int.ceil_eq_iff]
  have h1 : 4 * (((n : ℤ) + 6) / 4) ≤ (n : ℤ) + 6 := Int.mul_ediv_self_le (by norm_num)
  have h2 : (n : ℤ) + 6 < 4 * (((n : ℤ) + 6) / 4) + 4 := by omega
  have h1' : (4 : ℝ) * ((((n : ℤ) + 6) / 4 : ℤ) : ℝ) ≤ (n : ℝ) + 6 := by exact_mod_cast h1
  have h2' : (n : ℝ) + 3 ≤ (4 : ℝ) * ((((n : ℤ) + 6) / 4 : ℤ) : ℝ) := by
    have : (n : ℤ) + 3 ≤ 4 * (((n : ℤ) + 6) / 4) := by omega
    exact_mod_cast this
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith

theorem count_total (n : ℕ) (hn : 2 ≤ n) :
    2 * K n - 1 + 2 * qInt n + (if Even n then 1 else 0) = (A n : ℤ) := by
  rw [K_eq, qInt_eq]
  unfold A b
  rcases Nat.even_or_odd n with he | ho
  · have : n % 2 = 0 := Nat.even_iff.mp he
    rw [if_pos he]; split_ifs <;> push_cast <;> omega
  · have : n % 2 = 1 := Nat.odd_iff.mp ho
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)]; split_ifs <;> push_cast <;> omega

theorem count_pos (n : ℕ) (hn : 2 ≤ n) :
    rootsIn (P n) (Set.Ioi 0) = if Even n then 1 else 0 := by
  unfold rootsIn
  split_ifs with he
  · obtain ⟨y, hy, huniq⟩ := lemma_6_even n he hn
    rw [Set.ncard_eq_one]
    exact ⟨y, Set.ext fun z => ⟨fun hz => huniq z hz, fun hz => hz ▸ hy⟩⟩
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have : {y : ℝ | y ∈ Set.Ioi 0 ∧ (P n).IsRoot y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => lemma_6_odd n ho z hz.1 hz.2
    rw [this, Set.ncard_empty]

/-! ## Formula (2) -/

theorem formula_2 (n : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 (Real.pi / 4)) (t : ℝ)
    (ht : t = 2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) ∨
      t = 2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ))) :
    (P n).eval (-t ^ 2 / 2) = t ^ n * ‖Complex.exp (θ * Complex.I) - t‖ *
      Real.sin (n * θ + Complex.arg (Complex.exp (θ * Complex.I) - t)) / Real.sin θ := by
  obtain ⟨h0, h1⟩ := hθ
  have hpi := Real.pi_pos
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcos2 : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
  set w := Real.sqrt (2 * Real.cos (2 * θ)) with hw
  have hw2 : w ^ 2 = 4 * c ^ 2 - 2 := by rw [hw, Real.sq_sqrt (by linarith)]; rw [hc2]; ring
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htpos : 0 < t := by
    rcases ht with rfl | rfl
    · positivity
    · nlinarith
  have htq : t ^ 2 + 2 = 4 * c * t := by rcases ht with rfl | rfl <;> nlinarith
  have hy : -t ^ 2 / 2 < 0 := by nlinarith
  have hsq : Real.sqrt (-2 * (-t ^ 2 / 2)) = t := by
    rw [show -2 * (-t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq htpos.le]
  have hx : (1 - -t ^ 2 / 2) / t = 2 * c := by
    field_simp; linarith
  rw [lemma_2 n _ hy, hsq, hx]
  -- the complex side
  set z : ℂ := Complex.exp (θ * Complex.I) - t with hz
  have hzre : z.re = c - t := by
    simp [hz, Complex.exp_ofReal_mul_I_re, hc]
  have hzim : z.im = s := by
    simp [hz, Complex.exp_ofReal_mul_I_im, hs]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzim; simp at hzim; linarith
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsum : ‖z‖ * Real.sin (n * θ + Complex.arg z) =
      Real.sin (n * θ) * (c - t) + Real.cos (n * θ) * s := by
    rw [Real.sin_add, Complex.sin_arg, Complex.cos_arg hz0, hzre, hzim]
    field_simp
  have e1 : (Chebyshev.S ℝ (n : ℤ)).eval (2 * c) * s = Real.sin ((n + 1) * θ) := by
    have := Chebyshev.S_two_mul_real_cos θ (n : ℤ); push_cast at this; exact this
  have e2 : (Chebyshev.S ℝ ((n : ℤ) - 1)).eval (2 * c) * s = Real.sin (n * θ) := by
    have := Chebyshev.S_two_mul_real_cos θ ((n : ℤ) - 1); push_cast at this
    rw [this]; ring_nf
  have e3 : Real.sin ((n + 1) * θ) = Real.sin (n * θ) * c + Real.cos (n * θ) * s := by
    rw [add_mul, one_mul, Real.sin_add]
  rw [eq_div_iff hs0.ne']
  linear_combination (t ^ n) * e1 - (t ^ n * t) * e2 + (t ^ n) * e3 - (t ^ n) * hsum

/-! ## The two branches -/

/-- `w(θ) = √(2 cos 2θ)`. -/
noncomputable def wf (θ : ℝ) : ℝ := Real.sqrt (2 * Real.cos (2 * θ))

theorem cos_facts (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    0 ≤ Real.cos (2 * θ) ∧ Real.sqrt 2 / 2 ≤ Real.cos θ := by
  have hpi := Real.pi_pos
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩, ?_⟩
  rw [← Real.cos_pi_div_four]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1

theorem wf_sq (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    wf θ ^ 2 = 4 * Real.cos θ ^ 2 - 2 := by
  rw [wf, Real.sq_sqrt (by linarith [(cos_facts θ h0 h1).1]), Real.cos_two_mul]; ring

theorem wf_nonneg (θ : ℝ) : 0 ≤ wf θ := Real.sqrt_nonneg _

theorem sqrt2_facts : Real.sqrt 2 ^ 2 = 2 ∧ 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := by positivity
  exact ⟨h2, h0, by nlinarith⟩

/-- `2c + w` is strictly decreasing on `[0, π/4]`. -/
theorem sum_strictAnti : StrictAntiOn (fun θ => 2 * Real.cos θ + wf θ) (Set.Icc 0 (Real.pi / 4)) := by
  intro a ha b hb hab
  have hpi := Real.pi_pos
  have hc : Real.cos b < Real.cos a :=
    Real.cos_lt_cos_of_nonneg_of_le_pi ha.1 (by linarith [hb.2]) hab
  have hw : wf b ≤ wf a := by
    unfold wf
    apply Real.sqrt_le_sqrt
    have : Real.cos (2 * b) ≤ Real.cos (2 * a) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [hb.2]) (by linarith)
    linarith
  simp only
  linarith

theorem t2_eq (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    2 * Real.cos θ - wf θ = 2 / (2 * Real.cos θ + wf θ) := by
  have hc := (cos_facts θ h0 h1).2
  have hs := sqrt2_facts
  have hpos : 0 < 2 * Real.cos θ + wf θ := by linarith [wf_nonneg θ]
  rw [eq_div_iff hpos.ne']
  nlinarith [wf_sq θ h0 h1]

theorem t2_pos (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) : 0 < 2 * Real.cos θ - wf θ := by
  rw [t2_eq θ h0 h1]
  have hc := (cos_facts θ h0 h1).2
  have hs := sqrt2_facts
  have : 0 < 2 * Real.cos θ + wf θ := by linarith [wf_nonneg θ]
  positivity

theorem wf_zero : wf 0 = Real.sqrt 2 := by simp [wf]

theorem wf_pi_div_four : wf (Real.pi / 4) = 0 := by
  simp [wf, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]

theorem continuous_wf : Continuous wf := by unfold wf; fun_prop

theorem branch_2_bijOn :
    Set.BijOn (fun θ : ℝ => -(2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ))) ^ 2 / 2)
      (Set.Ioo 0 (Real.pi / 4)) (Set.Ioo (-1) R) := by
  have hpi := Real.pi_pos
  have hs := sqrt2_facts
  set f : ℝ → ℝ := fun θ => -(2 * Real.cos θ - wf θ) ^ 2 / 2 with hf
  change Set.BijOn f _ _
  have anti : StrictAntiOn f (Set.Icc 0 (Real.pi / 4)) := by
    intro a ha b hb hab
    have h := sum_strictAnti ha hb hab
    simp only at h
    have ta := t2_pos a ha.1 ha.2
    have tb := t2_pos b hb.1 hb.2
    have hsa : 0 < 2 * Real.cos a + wf a := by linarith [wf_nonneg a, (cos_facts a ha.1 ha.2).2]
    have hsb : 0 < 2 * Real.cos b + wf b := by linarith [wf_nonneg b, (cos_facts b hb.1 hb.2).2]
    have : 2 * Real.cos a - wf a < 2 * Real.cos b - wf b := by
      rw [t2_eq a ha.1 ha.2, t2_eq b hb.1 hb.2]
      exact div_lt_div_of_pos_left (by norm_num) hsb h
    simp only [hf]
    nlinarith
  have f0 : f 0 = R := by
    simp only [hf, wf_zero, Real.cos_zero, R]; nlinarith [hs.1]
  have f1 : f (Real.pi / 4) = -1 := by
    simp only [hf, wf_pi_div_four, Real.cos_pi_div_four]; nlinarith [hs.1]
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / 4)) := by
    have := continuous_wf; simp only [hf]; fun_prop
  have hle : (0 : ℝ) ≤ Real.pi / 4 := by linarith
  refine ⟨fun θ hθ => ?_, anti.injOn.mono Set.Ioo_subset_Icc_self, fun y hy => ?_⟩
  · have h1 := anti ⟨hθ.1.le, hθ.2.le⟩ ⟨hle, le_rfl⟩ hθ.2
    have h2 := anti ⟨le_rfl, hle⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    rw [f1] at h1; rw [f0] at h2
    exact ⟨h1, h2⟩
  · have := intermediate_value_Ioo' hle hcont
    rw [f0, f1] at this
    exact this hy

theorem branch_1_bijOn :
    Set.BijOn (fun θ : ℝ => -(2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ))) ^ 2 / 2)
      (Set.Ioo 0 (Real.pi / 4)) (Set.Ioo L (-1)) := by
  have hpi := Real.pi_pos
  have hs := sqrt2_facts
  set f : ℝ → ℝ := fun θ => -(2 * Real.cos θ + wf θ) ^ 2 / 2 with hf
  change Set.BijOn f _ _
  have mono : StrictMonoOn f (Set.Icc 0 (Real.pi / 4)) := by
    intro a ha b hb hab
    have h := sum_strictAnti ha hb hab
    simp only at h
    have hsb : 0 < 2 * Real.cos b + wf b := by linarith [wf_nonneg b, (cos_facts b hb.1 hb.2).2]
    simp only [hf]
    nlinarith
  have f0 : f 0 = L := by
    simp only [hf, wf_zero, Real.cos_zero, L]; nlinarith [hs.1]
  have f1 : f (Real.pi / 4) = -1 := by
    simp only [hf, wf_pi_div_four, Real.cos_pi_div_four]; nlinarith [hs.1]
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / 4)) := by
    have := continuous_wf; simp only [hf]; fun_prop
  have hle : (0 : ℝ) ≤ Real.pi / 4 := by linarith
  refine ⟨fun θ hθ => ?_, mono.injOn.mono Set.Ioo_subset_Icc_self, fun y hy => ?_⟩
  · have h1 := mono ⟨hθ.1.le, hθ.2.le⟩ ⟨hle, le_rfl⟩ hθ.2
    have h2 := mono ⟨le_rfl, hle⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    rw [f1] at h1; rw [f0] at h2
    exact ⟨h2, h1⟩
  · have := intermediate_value_Ioo hle hcont
    rw [f0, f1] at this
    exact this hy

/-! ## Lemma 4 -/

theorem arg_eq_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    Complex.arg z = Real.pi / 2 - Real.arctan (z.re / z.im) := by
  rw [Complex.arg_of_im_pos hz]
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan (z.re / z.im)
  have h2 := Real.arctan_lt_pi_div_two (z.re / z.im)
  rw [← Real.arccos_cos (x := Real.pi / 2 - Real.arctan (z.re / z.im)) (by linarith) (by linarith)]
  congr 1
  rw [Real.cos_pi_div_two_sub, Real.sin_arctan, Complex.norm_def, Complex.normSq_apply]
  have hs : 0 < 1 + (z.re / z.im) ^ 2 := by positivity
  rw [show 1 + (z.re / z.im) ^ 2 = (z.re * z.re + z.im * z.im) / z.im ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hz.le]
  have : 0 < Real.sqrt (z.re * z.re + z.im * z.im) := Real.sqrt_pos.mpr (by nlinarith)
  field_simp

/-- The point `e^{iθ} - t₂` on branch 2. -/
noncomputable def z2 (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) - ((2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)

theorem z2_re (θ : ℝ) : (z2 θ).re = wf θ - Real.cos θ := by
  simp [z2, Complex.exp_ofReal_mul_I_re, wf, Complex.cos_ofReal_re]; ring

theorem z2_im (θ : ℝ) : (z2 θ).im = Real.sin θ := by
  simp [z2, Complex.exp_ofReal_mul_I_im]

/-- `cot β₂ = (w - c)/s`. -/
noncomputable def u2 (θ : ℝ) : ℝ := (wf θ - Real.cos θ) / Real.sin θ

theorem u2_hasDerivAt (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 4) :
    HasDerivAt u2 (((-(4 * Real.sin (2 * θ)) / (2 * wf θ) + Real.sin θ) * Real.sin θ -
      (wf θ - Real.cos θ) * Real.cos θ) / Real.sin θ ^ 2) θ := by
  have hpi := Real.pi_pos
  have hc2 : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hf : HasDerivAt (fun x => 2 * Real.cos (2 * x)) (-(4 * Real.sin (2 * θ))) θ := by
    have := (((hasDerivAt_id θ).const_mul 2).cos).const_mul 2
    simp only [id, mul_one] at this
    exact this.congr_deriv (by ring)
  have hw : HasDerivAt wf (-(4 * Real.sin (2 * θ)) / (2 * wf θ)) θ := by
    unfold wf; exact hf.sqrt (by positivity)
  exact (hw.sub (Real.hasDerivAt_cos θ)).div (Real.hasDerivAt_sin θ) hs.ne' |>.congr_deriv (by simp only [Pi.sub_apply]; ring)

theorem u2_strictAnti : StrictAntiOn u2 (Set.Ioc 0 (Real.pi / 4)) := by
  have hpi := Real.pi_pos
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 4))
  · intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    unfold u2
    exact ((continuous_wf.sub Real.continuous_cos).continuousAt.div
      Real.continuous_sin.continuousAt hs.ne').continuousWithinAt
  · intro θ hθ
    rw [interior_Ioc] at hθ
    obtain ⟨h0, h1⟩ := hθ
    rw [(u2_hasDerivAt θ h0 h1).deriv]
    have hc2 : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hW : 0 < wf θ := by unfold wf; positivity
    have hW2 := wf_sq θ h0.le h1.le
    have hsc := Real.sin_sq_add_cos_sq θ
    have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    apply div_neg_of_neg_of_pos _ (by positivity)
    rw [h2]
    have hWc : wf θ < 2 * Real.cos θ := by nlinarith
    have key : ((-(4 * (2 * Real.sin θ * Real.cos θ)) / (2 * wf θ) + Real.sin θ) * Real.sin θ -
        (wf θ - Real.cos θ) * Real.cos θ) * wf θ = wf θ - 2 * Real.cos θ := by
      field_simp
      nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith

theorem beta2_eq (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    Complex.arg (z2 θ) = Real.pi / 2 - Real.arctan (u2 θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [arg_eq_of_im_pos _ (by rw [z2_im]; exact hs), z2_re, z2_im, u2]

theorem lemma_4 :
    StrictMonoOn (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ))) (Set.Ioc 0 (Real.pi / 4)) ∧
    Filter.Tendsto (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Complex.arg (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) -
      ((2 * Real.cos (Real.pi / 4) - Real.sqrt (2 * Real.cos (2 * (Real.pi / 4))) : ℝ) : ℂ)) =
      3 * Real.pi / 4 := by
  have hpi := Real.pi_pos
  have hs2 := sqrt2_facts
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    change Complex.arg (z2 a) < Complex.arg (z2 b)
    rw [beta2_eq a ha.1 (by linarith [ha.2]), beta2_eq b hb.1 (by linarith [hb.2])]
    have := u2_strictAnti ha hb hab
    have := Real.arctan_strictMono this
    linarith
  · change Filter.Tendsto (fun θ => Complex.arg (z2 θ)) _ _
    have hz0 : z2 0 = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
      simp [z2]; ring
    have hcont : ContinuousAt (fun θ => Complex.arg (z2 θ)) 0 := by
      apply ContinuousAt.comp (g := Complex.arg)
      · rw [hz0]
        apply Complex.continuousAt_arg
        rw [Complex.mem_slitPlane_iff]; left; simp; linarith [hs2.2.1, show (1 : ℝ) < Real.sqrt 2 by nlinarith]
      · unfold z2; fun_prop
    have hv : Complex.arg (z2 0) = 0 := by
      rw [hz0]; exact Complex.arg_ofReal_of_nonneg (by nlinarith)
    have := hcont.tendsto
    rw [hv] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  · change Complex.arg (z2 (Real.pi / 4)) = _
    rw [beta2_eq _ (by linarith) (by linarith), u2, wf_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [show (0 - Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) = -1 by field_simp; ring, Real.arctan_neg,
      Real.arctan_one]
    ring

/-! ## The count on `(-1, R)` -/

/-- The phase `Φ₂(θ) = nθ + β₂(θ)` on branch 2. -/
noncomputable def Phi2 (n : ℕ) (θ : ℝ) : ℝ := n * θ + Complex.arg (z2 θ)

theorem Phi2_strictMono (n : ℕ) : StrictMonoOn (Phi2 n) (Set.Ioc 0 (Real.pi / 4)) := by
  intro a ha b hb hab
  have h := lemma_4.1 ha hb hab
  change Complex.arg (z2 a) < Complex.arg (z2 b) at h
  unfold Phi2
  have : (n : ℝ) * a ≤ n * b := mul_le_mul_of_nonneg_left hab.le (Nat.cast_nonneg n)
  linarith

theorem Phi2_pi_div_four (n : ℕ) : Phi2 n (Real.pi / 4) = q n * Real.pi := by
  have h := lemma_4.2.2
  change Complex.arg (z2 (Real.pi / 4)) = _ at h
  unfold Phi2 q; rw [h]; ring

theorem z2_im_pos (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) : 0 < (z2 θ).im := by
  rw [z2_im]; exact Real.sin_pos_of_pos_of_lt_pi h0 h1

theorem Phi2_continuousOn (n : ℕ) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (Phi2 n) (Set.Icc a (Real.pi / 4)) := by
  intro θ hθ
  have hpi := Real.pi_pos
  apply ContinuousAt.continuousWithinAt
  unfold Phi2
  apply ContinuousAt.add (by fun_prop)
  apply ContinuousAt.comp (g := Complex.arg)
  · apply Complex.continuousAt_arg
    rw [Complex.mem_slitPlane_iff]; right
    exact (z2_im_pos θ (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
  · unfold z2; fun_prop

theorem Phi2_pos (n : ℕ) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) : 0 < Phi2 n θ := by
  unfold Phi2
  have h := z2_im_pos θ h0 h1
  have : 0 < Complex.arg (z2 θ) := by
    rcases (Complex.arg_nonneg_iff.mpr h.le).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have := Complex.arg_eq_zero_iff.mp h'.symm
      linarith [this.2]
  have : (0 : ℝ) ≤ n * θ := by positivity
  linarith

theorem root_iff_sin_Phi2 (n : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4)) :
    (P n).IsRoot (-(2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ))) ^ 2 / 2) ↔
      Real.sin (Phi2 n θ) = 0 := by
  have hpi := Real.pi_pos
  rw [IsRoot.def, formula_2 n θ ⟨hθ.1, hθ.2.le⟩ _ (Or.inr rfl)]
  have ht := t2_pos θ hθ.1.le hθ.2.le
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have hz : 0 < ‖z2 θ‖ := norm_pos_iff.mpr fun h => by
    have := z2_im_pos θ hθ.1 (by linarith [hθ.2]); rw [h] at this; simp at this
  unfold wf at ht
  change _ * ‖z2 θ‖ * Real.sin (n * θ + Complex.arg (z2 θ)) / _ = 0 ↔ _
  unfold Phi2
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h (pow_ne_zero _ ht.ne')
        · exact absurd h hz.ne'
      · exact h
    · exact absurd h hs.ne'
  · intro h; rw [h]; simp

theorem count_neg_one_R (n : ℕ) (hn : 2 ≤ n) : (rootsIn (P n) (Set.Ioo (-1) R) : ℤ) = K n := by
  have hpi := Real.pi_pos
  set f2 : ℝ → ℝ := fun θ => -(2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ))) ^ 2 / 2 with hf2
  set Sθ := {θ : ℝ | θ ∈ Set.Ioo 0 (Real.pi / 4) ∧ Real.sin (Phi2 n θ) = 0} with hSθ
  set T := {k : ℤ | 0 < k ∧ (k : ℝ) < q n} with hT
  have hbij := branch_2_bijOn
  -- step 1: roots on `(-1, R)` are the image of `Sθ`
  have step1 : {y : ℝ | y ∈ Set.Ioo (-1) R ∧ (P n).IsRoot y} = f2 '' Sθ := by
    ext y
    constructor
    · rintro ⟨hy, hr⟩
      obtain ⟨θ, hθ, rfl⟩ := hbij.surjOn hy
      exact ⟨θ, ⟨hθ, (root_iff_sin_Phi2 n θ hθ).mp hr⟩, rfl⟩
    · rintro ⟨θ, ⟨hθ, hs⟩, rfl⟩
      exact ⟨hbij.mapsTo hθ, (root_iff_sin_Phi2 n θ hθ).mpr hs⟩
  have c1 : rootsIn (P n) (Set.Ioo (-1) R) = Sθ.ncard := by
    unfold rootsIn; rw [step1]
    exact (hbij.injOn.mono fun θ h => h.1).ncard_image
  -- step 2: `Sθ` corresponds to the integers `0 < k < q`
  set g : ℝ → ℝ := fun θ => Phi2 n θ / Real.pi with hg
  have step2 : g '' Sθ = (Int.cast : ℤ → ℝ) '' T := by
    ext r
    constructor
    · rintro ⟨θ, ⟨hθ, hs⟩, rfl⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      refine ⟨k, ⟨?_, ?_⟩, ?_⟩
      · have := Phi2_pos n θ hθ.1 (by linarith [hθ.2])
        rw [← hk] at this
        have : (0 : ℝ) < k := by nlinarith
        exact_mod_cast this
      · have := Phi2_strictMono n ⟨hθ.1, hθ.2.le⟩ ⟨by linarith, le_rfl⟩ hθ.2
        rw [← hk, Phi2_pi_div_four] at this
        nlinarith
      · simp only [hg]; rw [← hk]; field_simp
    · rintro ⟨k, ⟨hk0, hkq⟩, rfl⟩
      have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
      -- a point `θ₀` with `Φ₂(θ₀) < kπ`
      have hlim : Filter.Tendsto (Phi2 n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := lemma_4.2.1
        change Filter.Tendsto (fun θ => Complex.arg (z2 θ)) _ _ at h
        have h' : Filter.Tendsto (fun θ : ℝ => (n : ℝ) * θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have : Filter.Tendsto (fun θ : ℝ => (n : ℝ) * θ) (nhds 0) (nhds ((n : ℝ) * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          simpa using this.mono_left nhdsWithin_le_nhds
        have h3 := h'.add h
        simp only [zero_add] at h3
        exact h3
      have hev : ∀ᶠ θ in nhdsWithin 0 (Set.Ioi 0), Phi2 n θ < k * Real.pi ∧ θ ∈ Set.Ioo 0 (Real.pi / 4) := by
        refine (hlim.eventually (gt_mem_nhds (by positivity))).and ?_
        exact Ioo_mem_nhdsGT (by linarith)
      obtain ⟨θ₀, hθ₀, hθ₀'⟩ := hev.exists
      have hcont := Phi2_continuousOn n θ₀ hθ₀'.1
      have hend : k * Real.pi < Phi2 n (Real.pi / 4) := by
        rw [Phi2_pi_div_four]; nlinarith
      obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Ioo hθ₀'.2.le hcont ⟨hθ₀, hend⟩
      refine ⟨θ, ⟨⟨by linarith [hθ.1, hθ₀'.1], hθ.2⟩, ?_⟩, ?_⟩
      · rw [hθv]; exact Real.sin_int_mul_pi k
      · simp only [hg]; rw [hθv]; field_simp
  have ginj : Set.InjOn g Sθ := by
    intro a ha b hb hab
    simp only [hg] at hab
    have hab' : Phi2 n a = Phi2 n b := by field_simp at hab; linarith
    exact (Phi2_strictMono n).injOn ⟨ha.1.1, ha.1.2.le⟩ ⟨hb.1.1, hb.1.2.le⟩ hab'
  have c2 : Sθ.ncard = T.ncard := by
    rw [← ginj.ncard_image, step2, Set.ncard_image_of_injective _ Int.cast_injective]
  -- step 3: `T = (0, ⌈q⌉)`
  have hTeq : T = ↑(Finset.Ioo (0 : ℤ) ⌈q n⌉) := by
    ext k; simp [hT, Int.lt_ceil]
  have hq : 0 < q n := by unfold q; positivity
  have hc : 1 ≤ ⌈q n⌉ := by rw [Int.one_le_ceil_iff]; exact hq
  rw [c1, c2, hTeq, Set.ncard_coe_finset, Int.card_Ioo, K]
  omega

/-! ## Lemma 5 -/

/-- The point `e^{iθ} - t₁` on branch 1. -/
noncomputable def z1 (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) - ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)

theorem z1_re (θ : ℝ) : (z1 θ).re = -(Real.cos θ + wf θ) := by
  simp [z1, Complex.exp_ofReal_mul_I_re, wf, Complex.cos_ofReal_re]; ring

theorem z1_im (θ : ℝ) : (z1 θ).im = Real.sin θ := by
  simp [z1, Complex.exp_ofReal_mul_I_im]

/-- `-cot β₁ = (c + w)/s`. -/
noncomputable def u1 (θ : ℝ) : ℝ := (Real.cos θ + wf θ) / Real.sin θ

theorem beta1_eq (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    Complex.arg (z1 θ) = Real.pi / 2 + Real.arctan (u1 θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [arg_eq_of_im_pos _ (by rw [z1_im]; exact hs), z1_re, z1_im, u1, neg_div, Real.arctan_neg]
  ring

theorem u1_hasDerivAt (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 4) :
    HasDerivAt u1 (((-Real.sin θ + -(4 * Real.sin (2 * θ)) / (2 * wf θ)) * Real.sin θ -
      (Real.cos θ + wf θ) * Real.cos θ) / Real.sin θ ^ 2) θ := by
  have hpi := Real.pi_pos
  have hc2 : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hf : HasDerivAt (fun x => 2 * Real.cos (2 * x)) (-(4 * Real.sin (2 * θ))) θ := by
    have := (((hasDerivAt_id θ).const_mul 2).cos).const_mul 2
    simp only [id, mul_one] at this
    exact this.congr_deriv (by ring)
  have hw : HasDerivAt wf (-(4 * Real.sin (2 * θ)) / (2 * wf θ)) θ := by
    unfold wf; exact hf.sqrt (by positivity)
  exact ((Real.hasDerivAt_cos θ).add hw).div (Real.hasDerivAt_sin θ) hs.ne'

theorem lemma_5_arch :
    (∀ θ ∈ Set.Ioo 0 (Real.pi / 4), HasDerivAt (fun θ : ℝ => Complex.arg
      (Complex.exp (θ * Complex.I) -
        ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (1 - 2 * Real.cos θ / Real.sqrt (2 * Real.cos (2 * θ))) θ) ∧
    Filter.Tendsto (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) ∧
    Complex.arg (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) -
      ((2 * Real.cos (Real.pi / 4) + Real.sqrt (2 * Real.cos (2 * (Real.pi / 4))) : ℝ) : ℂ)) =
      3 * Real.pi / 4 := by
  have hpi := Real.pi_pos
  have hs2 := sqrt2_facts
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨h0, h1⟩ := hθ
    change HasDerivAt (fun θ => Complex.arg (z1 θ)) _ θ
    have hc2 : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hW : 0 < wf θ := by unfold wf; positivity
    have hW2 := wf_sq θ h0.le h1.le
    have hsc := Real.sin_sq_add_cos_sq θ
    have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have heq : (fun θ => Complex.arg (z1 θ)) =ᶠ[nhds θ] fun x => Real.pi / 2 + Real.arctan (u1 x) := by
      filter_upwards [Ioo_mem_nhds h0 (show θ < Real.pi by linarith)] with x hx
      exact beta1_eq x hx.1 hx.2
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    have hd := ((u1_hasDerivAt θ h0 h1).arctan).const_add (Real.pi / 2)
    convert hd using 1
    change 1 - 2 * Real.cos θ / wf θ = _
    rw [u1, h2]
    field_simp
    nlinarith [hW2, hsc]
  · change Filter.Tendsto (fun θ => Complex.arg (z1 θ)) _ _
    have hz0 : z1 0 = ((-(1 + Real.sqrt 2) : ℝ) : ℂ) := by
      simp [z1]; ring
    have hlim := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := z1 0) (by rw [hz0]; simp; linarith [hs2.2.1]) (by rw [hz0]; simp)
    apply hlim.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((by unfold z1; fun_prop : Continuous z1).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by linarith)] with x hx
      rw [z1_im]; exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le
  · change Complex.arg (z1 (Real.pi / 4)) = _
    rw [beta1_eq _ (by linarith) (by linarith), u1, wf_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [show (Real.sqrt 2 / 2 + 0) / (Real.sqrt 2 / 2) = 1 by rw [add_zero]; field_simp, Real.arctan_one]
    ring

end ManjiJung2026RS



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open ManjiJung2026RS in
theorem solution :
    (∀ θ ∈ Set.Ioo 0 (Real.pi / 4), HasDerivAt (fun θ : ℝ => Complex.arg
      (Complex.exp (θ * Complex.I) -
        ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (1 - 2 * Real.cos θ / Real.sqrt (2 * Real.cos (2 * θ))) θ) ∧
    Filter.Tendsto (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) ∧
    Complex.arg (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) -
      ((2 * Real.cos (Real.pi / 4) + Real.sqrt (2 * Real.cos (2 * (Real.pi / 4))) : ℝ) : ℂ)) =
      3 * Real.pi / 4 := by
  apply ManjiJung2026RS.lemma_5_arch <;> assumption
