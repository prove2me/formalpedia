-- Prove2me | solution 1 for DerivativeChainPrivate.schoenberg_departure_variance_budget
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T16:49:48.565707+00:00
-- url     : https://prove2.me/submissions/ffda350d-f8c6-4549-82a8-610f58862489

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (V W : ℕ → ℝ)
    (hV1 : V 1 = 0)
    (hV_nonneg : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ V m)
    (hmono : ∀ m, 2 ≤ m → m ≤ n →
      ((m : ℝ) - 1) * V (m - 1) ≤ ((m : ℝ) - 2) * V m)
    (hW : ∀ m, 2 ≤ m → m ≤ n →
      W m ≤ (1 / (m : ℝ)) *
        (Real.sqrt (2 * V m) + Real.sqrt (((m : ℝ) - 2) * V m - ((m : ℝ) - 1) * V (m - 1))) ^ 2 +
        V (m - 1) / (m : ℝ)) :
    ∑ m ∈ Finset.Icc 2 n, W m ≤ (2 + Real.sqrt 3) * V n := by
  have hstep : ∀ m ∈ Finset.Icc 2 n,
      W m ≤ (2 + Real.sqrt 3) * (V m - V (m - 1)) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hVm : 0 ≤ V m := hV_nonneg m (by omega) hmn
    have hVm1 : 0 ≤ V (m - 1) := hV_nonneg (m - 1) (by omega) (by omega)
    set D : ℝ := ((m : ℝ) - 2) * V m - ((m : ℝ) - 1) * V (m - 1) with hD_def
    have hD : 0 ≤ D := sub_nonneg.mpr (hmono m hm2 hmn)
    have hV_le : V (m - 1) ≤ V m := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      nlinarith [hmono m hm2 hmn]
    have hDV_le : (D + V m) / (m : ℝ) ≤ V m - V (m - 1) := by
      rw [div_le_iff₀ hm_pos]
      rw [hD_def]
      nlinarith
    -- Young's inequality with η = 1 + √3:
    -- (a + b)^2 ≤ (1 + 1/η) a^2 + (1 + η) b^2, where 2*(1 + 1/η) + 1 = 1 + η = 2 + √3
    set a : ℝ := Real.sqrt (2 * V m)
    set b : ℝ := Real.sqrt D
    have ha2 : a ^ 2 = 2 * V m := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = D := Real.sq_sqrt hD
    have hη_pos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hyoung : (a + b) ^ 2 ≤ ((1 + Real.sqrt 3) / 2) * a ^ 2 + (2 + Real.sqrt 3) * b ^ 2 := by
      have hquad : 0 ≤ (a - (1 + Real.sqrt 3) * b) ^ 2 := sq_nonneg _
      have hexp : ((1 + Real.sqrt 3) / 2 * a ^ 2 + (2 + Real.sqrt 3) * b ^ 2) - (a + b) ^ 2 =
          (a - (1 + Real.sqrt 3) * b) ^ 2 / (1 + Real.sqrt 3) := by
        field_simp
        nlinarith [hsq3]
      have hdiv : 0 ≤ (a - (1 + Real.sqrt 3) * b) ^ 2 / (1 + Real.sqrt 3) :=
        div_nonneg hquad hη_pos.le
      linarith
    have hW_m := hW m hm2 hmn
    have hcomb : (1 / (m : ℝ)) * (a + b) ^ 2 + V (m - 1) / (m : ℝ) ≤
        (2 + Real.sqrt 3) * ((D + V m) / (m : ℝ)) := by
      have h1 : (a + b) ^ 2 + V (m - 1) ≤ (2 + Real.sqrt 3) * (D + V m) := by
        rw [ha2, hb2] at hyoung
        nlinarith
      calc
        (1 / (m : ℝ)) * (a + b) ^ 2 + V (m - 1) / (m : ℝ)
            = ((a + b) ^ 2 + V (m - 1)) / (m : ℝ) := by ring
        _ ≤ ((2 + Real.sqrt 3) * (D + V m)) / (m : ℝ) := by gcongr
        _ = (2 + Real.sqrt 3) * ((D + V m) / (m : ℝ)) := by ring
    have h2s3 : 0 ≤ 2 + Real.sqrt 3 := by positivity
    calc
      W m ≤ (1 / (m : ℝ)) * (a + b) ^ 2 + V (m - 1) / (m : ℝ) := hW_m
      _ ≤ (2 + Real.sqrt 3) * ((D + V m) / (m : ℝ)) := hcomb
      _ ≤ (2 + Real.sqrt 3) * (V m - V (m - 1)) := by gcongr
  have htelesc_all : ∀ N : ℕ, 2 ≤ N → ∑ m ∈ Finset.Icc 2 N, (V m - V (m - 1)) = V N - V 1 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have htelesc := htelesc_all n hn
  calc
    ∑ m ∈ Finset.Icc 2 n, W m
        ≤ ∑ m ∈ Finset.Icc 2 n, (2 + Real.sqrt 3) * (V m - V (m - 1)) :=
          Finset.sum_le_sum hstep
    _ = (2 + Real.sqrt 3) * ∑ m ∈ Finset.Icc 2 n, (V m - V (m - 1)) := by
          rw [← Finset.mul_sum]
    _ = (2 + Real.sqrt 3) * (V n - V 1) := by rw [htelesc]
    _ = (2 + Real.sqrt 3) * V n := by rw [hV1, sub_zero]

