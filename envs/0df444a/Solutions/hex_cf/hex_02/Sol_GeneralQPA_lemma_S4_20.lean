-- Prove2me | solution 1 for GeneralQPA.lemma_S4_20
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:09:10.913878+00:00
-- url     : https://prove2.me/submissions/8ca1962c-3eac-44d1-9f40-c58395cc06a5

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
set_option autoImplicit false
namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

noncomputable def GG (x : ℝ) (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (x + 1 + i)

lemma GG_id (x : ℝ) (m : ℕ) : GG (x - 1) m * (x + m) = GG x m * x := by
  induction m with
  | zero => simp [GG]
  | succ m ih =>
    unfold GG at *
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    have : (∏ i ∈ Finset.range m, (x - 1 + 1 + i)) * (x - 1 + 1 + m) * (x + (m + 1))
      = ((∏ i ∈ Finset.range m, (x - 1 + 1 + i)) * (x + m)) * (x + (m + 1)) := by ring
    rw [this, ih]; ring

lemma step_down (m : ℕ) (hm : 1 ≤ m) (b : ℤ) (hZ : 0 ≤ b ∨ b + m ≤ -1) :
    |GG ((b : ℝ) - 1) m| ≤ (1 + m) * |GG (b : ℝ) m| := by
  have h := congrArg abs (GG_id (b : ℝ) m)
  rw [abs_mul, abs_mul] at h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by linarith
  rcases hZ with hZ | hZ
  · have hb : (0 : ℝ) ≤ b := by exact_mod_cast hZ
    have h1 : |(b : ℝ) + m| = b + m := abs_of_nonneg (by linarith)
    have h2 : |(b : ℝ)| = b := abs_of_nonneg hb
    rw [h1, h2] at h
    have hpos : (0 : ℝ) < b + m := by linarith
    have : |GG ((b : ℝ) - 1) m| * (b + m) ≤ ((1 + m) * |GG (b : ℝ) m|) * (b + m) := by
      rw [h]
      have : (b : ℝ) ≤ (1 + m) * (b + m) := by nlinarith [mul_nonneg hm0 hb, mul_nonneg hm0 hm0]
      nlinarith [abs_nonneg (GG (b : ℝ) m)]
    exact le_of_mul_le_mul_right this hpos
  · have hb : (b : ℝ) + m ≤ -1 := by exact_mod_cast hZ
    have h1 : |(b : ℝ) + m| = -(b + m) := abs_of_nonpos (by linarith)
    have h2 : |(b : ℝ)| = -b := abs_of_nonpos (by linarith)
    rw [h1, h2] at h
    have hpos : (0 : ℝ) < -(b + m) := by linarith
    have : |GG ((b : ℝ) - 1) m| * (-(b + m)) ≤ ((1 + m) * |GG (b : ℝ) m|) * (-(b + m)) := by
      rw [h]
      have : -(b : ℝ) ≤ (1 + m) * (-(b + m)) := by nlinarith [mul_nonneg hm0 hpos.le]
      nlinarith [abs_nonneg (GG (b : ℝ) m)]
    exact le_of_mul_le_mul_right this hpos

lemma step_up (m : ℕ) (hm : 1 ≤ m) (b : ℤ) (hZ : 0 ≤ b ∨ b + m ≤ -1) :
    |GG ((b : ℝ) + 1) m| ≤ (1 + m) * |GG (b : ℝ) m| := by
  have h := congrArg abs (GG_id ((b : ℝ) + 1) m)
  rw [add_sub_cancel_right, abs_mul, abs_mul] at h
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases hZ with hZ | hZ
  · have hb : (0 : ℝ) ≤ b := by exact_mod_cast hZ
    have h1 : |(b : ℝ) + 1 + m| = b + 1 + m := abs_of_nonneg (by linarith)
    have h2 : |(b : ℝ) + 1| = b + 1 := abs_of_nonneg (by linarith)
    rw [h1, h2] at h
    have hpos : (0 : ℝ) < b + 1 := by linarith
    have : |GG ((b : ℝ) + 1) m| * (b + 1) ≤ ((1 + m) * |GG (b : ℝ) m|) * (b + 1) := by
      have e : |GG ((b : ℝ) + 1) m| * (b + 1) = |GG (b : ℝ) m| * (b + 1 + m) := h.symm
      rw [e]
      have : (b : ℝ) + 1 + m ≤ (1 + m) * (b + 1) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) hb]
      nlinarith [abs_nonneg (GG (b : ℝ) m)]
    exact le_of_mul_le_mul_right this hpos
  · have hb : (b : ℝ) + m ≤ -1 := by exact_mod_cast hZ
    have h1 : |(b : ℝ) + 1 + m| = -(b + 1 + m) := abs_of_nonpos (by linarith)
    have h2 : |(b : ℝ) + 1| = -(b + 1) := abs_of_nonpos (by linarith)
    rw [h1, h2] at h
    have hpos : (0 : ℝ) < -(b + 1) := by linarith
    have : |GG ((b : ℝ) + 1) m| * (-(b + 1)) ≤ ((1 + m) * |GG (b : ℝ) m|) * (-(b + 1)) := by
      have e : |GG ((b : ℝ) + 1) m| * (-(b + 1)) = |GG (b : ℝ) m| * (-(b + 1 + m)) := h.symm
      rw [e]
      have : -((b : ℝ) + 1 + m) ≤ (1 + m) * (-(b + 1)) := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ -(b : ℝ))]
      nlinarith [abs_nonneg (GG (b : ℝ) m)]
    exact le_of_mul_le_mul_right this hpos

lemma chain_down (m : ℕ) (hm : 1 ≤ m) (a : ℤ) (k : ℕ) (hZ : ∀ j : ℕ, j < k → (0 ≤ a - j ∨ a - j + m ≤ -1)) :
    |GG ((a : ℝ) - k) m| ≤ (1 + m) ^ k * |GG (a : ℝ) m| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj => hZ j (by omega))
    have hs := step_down m hm (a - k) (hZ k (by omega))
    push_cast at hs
    have e : (a : ℝ) - ((k + 1 : ℕ) : ℝ) = ((a : ℝ) - k) - 1 := by push_cast; ring
    rw [e, pow_succ]
    have hm0 : (0 : ℝ) ≤ 1 + m := by positivity
    calc _ ≤ (1 + (m:ℝ)) * |GG ((a : ℝ) - k) m| := hs
      _ ≤ (1 + (m:ℝ)) * ((1 + m) ^ k * |GG (a : ℝ) m|) := mul_le_mul_of_nonneg_left ih' hm0
      _ = _ := by ring

lemma chain_up (m : ℕ) (hm : 1 ≤ m) (a : ℤ) (k : ℕ)
    (hZ : ∀ j : ℕ, j < k → (0 ≤ a + j ∨ a + j + m ≤ -1)) :
    |GG ((a : ℝ) + k) m| ≤ (1 + m) ^ k * |GG (a : ℝ) m| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj => hZ j (by omega))
    have hs := step_up m hm (a + k) (hZ k (by omega))
    push_cast at hs
    have e : (a : ℝ) + ((k + 1 : ℕ) : ℝ) = ((a : ℝ) + k) + 1 := by push_cast; ring
    rw [e, pow_succ]
    have hm0 : (0 : ℝ) ≤ 1 + m := by positivity
    calc _ ≤ (1 + (m:ℝ)) * |GG ((a : ℝ) + k) m| := hs
      _ ≤ (1 + (m:ℝ)) * ((1 + m) ^ k * |GG (a : ℝ) m|) := mul_le_mul_of_nonneg_left ih' hm0
      _ = _ := by ring

lemma prod_Icc_range (m : ℕ) (h : ℕ → ℝ) :
    ∏ r ∈ Finset.Icc 1 m, h r = ∏ i ∈ Finset.range m, h (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

theorem main (C : ℝ) (hC : 0 < C) (t : ℤ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (a : ℤ) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ C * n →
      (∀ r ∈ Finset.Icc 1 m, a + (r : ℤ) ≠ 0) →
        |∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) + r))| ≤ K * (n : ℝ) ^ (2 * t.natAbs) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, t.natAbs = T := ⟨_, rfl⟩
  have hTt : t = T ∨ t = -(T : ℤ) := by omega
  have hT1 : (0 : ℝ) < (1 + T) ^ T := by positivity
  have hC1 : (0 : ℝ) < (1 + C) ^ T := by positivity
  refine ⟨(1 + T) ^ T + (1 + C) ^ T, 1, fun n hn a m hm hmC hne => ?_⟩
  rw [hT]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ (2 * T) := one_le_pow₀ hn1
  have hnpT : (n : ℝ) ^ T ≤ (n : ℝ) ^ (2 * T) := pow_le_pow_right₀ hn1 (by omega)
  have habs_t : |(t : ℝ)| = T := by
    have : |t| = (T : ℤ) := by rw [← hT]; exact Int.abs_eq_natAbs t
    have h2 : |(t : ℝ)| = ((|t| : ℤ) : ℝ) := by push_cast; rfl
    rw [h2, this]; simp
  by_cases hsmall : m ≤ T
  · -- crude
    have hfac : ∀ r ∈ Finset.Icc 1 m, |1 - (t : ℝ) / ((a : ℝ) + r)| ≤ 1 + T := by
      intro r hr
      have hx : (a : ℝ) + r ≠ 0 := by
        have := hne r hr
        intro h0; apply this
        have : ((a + r : ℤ) : ℝ) = 0 := by push_cast; exact h0
        exact_mod_cast this
      have hx1 : (1 : ℝ) ≤ |(a : ℝ) + r| := by
        have : a + (r : ℤ) ≠ 0 := hne r hr
        have : (1 : ℤ) ≤ |a + r| := Int.one_le_abs this
        have h3 : (1 : ℝ) ≤ ((|a + r| : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at h3; exact h3
      calc |1 - (t : ℝ) / ((a : ℝ) + r)| ≤ |(1 : ℝ)| + |(t : ℝ) / ((a : ℝ) + r)| := abs_sub _ _
        _ ≤ 1 + T := by
          rw [abs_div, habs_t, abs_one]
          have : (T : ℝ) / |(a : ℝ) + r| ≤ T := div_le_self (Nat.cast_nonneg T) hx1
          linarith
    rw [Finset.abs_prod]
    calc ∏ r ∈ Finset.Icc 1 m, |1 - (t : ℝ) / ((a : ℝ) + r)|
        ≤ ∏ r ∈ Finset.Icc 1 m, ((1 : ℝ) + T) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) hfac
      _ = (1 + T) ^ m := by simp
      _ ≤ (1 + T) ^ T := pow_le_pow_right₀ (by have : (0:ℝ) ≤ T := Nat.cast_nonneg T; linarith) hsmall
      _ ≤ _ := by nlinarith [pow_pos hC1 1, hnp]
  · push Not at hsmall
    by_cases hz : ∃ r ∈ Finset.Icc 1 m, a - t + (r : ℤ) = 0
    · obtain ⟨r, hr, h0⟩ := hz
      have : ∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) + r)) = 0 := by
        apply Finset.prod_eq_zero hr
        have hx : (a : ℝ) + r ≠ 0 := by
          intro h0'; apply hne r hr
          have : ((a + r : ℤ) : ℝ) = 0 := by push_cast; exact h0'
          exact_mod_cast this
        have : (a : ℝ) + r = t := by
          have : ((a - t + r : ℤ) : ℝ) = 0 := by rw [h0]; simp
          push_cast at this; linarith
        rw [this] at hx ⊢
        rw [div_self hx]; ring
      rw [this]; simp
      positivity
    · push Not at hz
      have hZa : 0 ≤ a ∨ a + m ≤ -1 := by
        by_contra hc; push Not at hc
        exact hne (-a).toNat (by simp [Finset.mem_Icc]; omega) (by omega)
      have hZt : 0 ≤ a - t ∨ a - t + m ≤ -1 := by
        by_contra hc; push Not at hc
        exact hz (-(a - t)).toNat (by simp [Finset.mem_Icc]; omega) (by omega)
      have hmT : T < m := hsmall
      -- rewrite the product
      have hGa : GG (a : ℝ) m ≠ 0 := by
        unfold GG
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        have := hne (i + 1) (by simp [Finset.mem_Icc]; simp at hi; omega)
        intro h0; apply this
        have : ((a + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast this
      have hP : ∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) + r))
          = GG ((a : ℝ) - t) m / GG (a : ℝ) m := by
        rw [prod_Icc_range, GG, GG, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        have := hne (i + 1) (by simp [Finset.mem_Icc]; simp at hi; omega)
        have hx : (a : ℝ) + 1 + i ≠ 0 := by
          intro h0; apply this
          have : ((a + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by push_cast; linarith
          exact_mod_cast this
        push_cast
        rw [show (a : ℝ) + ((i : ℝ) + 1) = a + 1 + i by ring]
        field_simp
        ring
      have hgapos : 0 < |GG (a : ℝ) m| := abs_pos.mpr hGa
      have hbound : |GG ((a : ℝ) - t) m| ≤ (1 + m) ^ T * |GG (a : ℝ) m| := by
        rcases hTt with ht | ht
        · have e : (a : ℝ) - t = (a : ℝ) - (T : ℕ) := by rw [ht]; simp
          rw [e]
          apply chain_down m hm
          intro j hj
          rw [ht] at hZt
          omega
        · have e : (a : ℝ) - t = (a : ℝ) + (T : ℕ) := by rw [ht]; simp
          rw [e]
          apply chain_up m hm
          intro j hj
          rw [ht] at hZt
          omega
      rw [hP, abs_div]
      rw [div_le_iff₀ hgapos] at *
      have hm1 : (1 : ℝ) + m ≤ (1 + C) * n := by nlinarith
      have hpw : ((1 : ℝ) + m) ^ T ≤ ((1 + C) * n) ^ T :=
        pow_le_pow_left₀ (by positivity) hm1 T
      rw [mul_pow] at hpw
      calc |GG ((a : ℝ) - t) m| ≤ (1 + m) ^ T * |GG (a : ℝ) m| := hbound
        _ ≤ ((1 + C) ^ T * (n : ℝ) ^ T) * |GG (a : ℝ) m| :=
            mul_le_mul_of_nonneg_right hpw (abs_nonneg _)
        _ ≤ (((1 + T) ^ T + (1 + C) ^ T) * (n : ℝ) ^ (2 * T)) * |GG (a : ℝ) m| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            nlinarith [pow_pos hC1 1, hnp, hnpT, pow_pos hT1 1, mul_nonneg hT1.le (by linarith : (0:ℝ) ≤ (n:ℝ)^(2*T) - 1), mul_le_mul_of_nonneg_left hnpT hC1.le]

end GeneralQPA

theorem solution (C : ℝ) (hC : 0 < C) (t : ℤ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (a : ℤ) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ C * n →
      (∀ r ∈ Finset.Icc 1 m, a + (r : ℤ) ≠ 0) →
        |∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) + r))| ≤ K * (n : ℝ) ^ (2 * t.natAbs) :=
  GeneralQPA.main C hC t
