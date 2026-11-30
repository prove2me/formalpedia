-- Prove2me | solution 1 for DerivativeChainPrivate.universal_cluster_recurrence_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T16:50:34.073738+00:00
-- url     : https://prove2.me/submissions/a315d86f-5f98-45de-8eca-1fac1cadf3e8

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution (p : ℕ) (hp : 1 ≤ p)
    (α₀ M₀ : ℝ) (hα0 : 0 < α₀) (hα1 : α₀ < Real.log 2) (hM0 : 0 ≤ M₀)
    (c : ℕ → ℝ)
    (hc_nonneg : ∀ d, 0 ≤ c d)
    (hc_init : ∀ d < p, c d ≤ M₀)
    (hc_rec : ∀ n : ℕ,
      c (p + n) ≤ ∑ r ∈ Finset.Icc 1 p, (α₀ ^ r / (Nat.factorial r : ℝ)) * c (p + n - r)) :
    ∀ n : ℕ, c (p + n) ≤ (α₀ / Real.log 2) ^ (n + 1) * M₀ := by
  set γ : ℝ := α₀ / Real.log 2 with hγ_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_pos : 0 < γ := div_pos hα0 hlog2
  have hγ_lt1 : γ < 1 := (div_lt_one hlog2).mpr hα1
  have hbound : ∀ d : ℕ, c d ≤ γ ^ (d + 1 - p) * M₀ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d < p
      · have hexp : d + 1 - p = 0 := by omega
        rw [hexp, pow_zero, one_mul]
        exact hc_init d hd
      · push_neg at hd
        set n : ℕ := d - p with hn_def
        have hd_eq : d = p + n := by omega
        have hexp_d : d + 1 - p = n + 1 := by omega
        rw [hexp_d, hd_eq]
        have hstep : ∀ r ∈ Finset.Icc 1 p,
            (α₀ ^ r / (Nat.factorial r : ℝ)) * c (p + n - r) ≤
              ((Real.log 2) ^ r / (Nat.factorial r : ℝ)) * (γ ^ (n + 1) * M₀) := by
          intro r hr
          rcases Finset.mem_Icc.mp hr with ⟨hr1, hrp⟩
          have hlt : p + n - r < d := by omega
          have hih := ih (p + n - r) hlt
          have hγ_pow : γ ^ (p + n - r + 1 - p) ≤ γ ^ (n + 1 - r) := by
            have hge : n + 1 - r ≤ p + n - r + 1 - p := by omega
            exact pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le hge
          have hcr : c (p + n - r) ≤ γ ^ (n + 1 - r) * M₀ :=
            hih.trans (mul_le_mul_of_nonneg_right hγ_pow hM0)
          have hα_eq : α₀ = Real.log 2 * γ := by
            rw [hγ_def]
            field_simp
          have hcoef : 0 ≤ α₀ ^ r / (Nat.factorial r : ℝ) := by positivity
          calc
            (α₀ ^ r / (Nat.factorial r : ℝ)) * c (p + n - r)
                ≤ (α₀ ^ r / (Nat.factorial r : ℝ)) * (γ ^ (n + 1 - r) * M₀) :=
                  mul_le_mul_of_nonneg_left hcr hcoef
            _ = ((Real.log 2) ^ r / (Nat.factorial r : ℝ)) * ((γ ^ r * γ ^ (n + 1 - r)) * M₀) := by
                  rw [hα_eq, mul_pow]
                  ring
            _ ≤ ((Real.log 2) ^ r / (Nat.factorial r : ℝ)) * (γ ^ (n + 1) * M₀) := by
                  have hpow_le : γ ^ r * γ ^ (n + 1 - r) ≤ γ ^ (n + 1) := by
                    rw [← pow_add]
                    have hge : n + 1 ≤ r + (n + 1 - r) := by omega
                    exact pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le hge
                  have hfac : 0 ≤ (Real.log 2) ^ r / (Nat.factorial r : ℝ) := by positivity
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hM0) hfac
        have hsum_le :
            c (p + n) ≤ (∑ r ∈ Finset.Icc 1 p, (Real.log 2) ^ r / (Nat.factorial r : ℝ)) *
              (γ ^ (n + 1) * M₀) := by
          calc
            c (p + n) ≤ ∑ r ∈ Finset.Icc 1 p, (α₀ ^ r / (Nat.factorial r : ℝ)) * c (p + n - r) :=
              hc_rec n
            _ ≤ ∑ r ∈ Finset.Icc 1 p, ((Real.log 2) ^ r / (Nat.factorial r : ℝ)) * (γ ^ (n + 1) * M₀) :=
              Finset.sum_le_sum hstep
            _ = (∑ r ∈ Finset.Icc 1 p, (Real.log 2) ^ r / (Nat.factorial r : ℝ)) * (γ ^ (n + 1) * M₀) := by
              rw [← Finset.sum_mul]
        have hexp_sum :
            ∑ r ∈ Finset.Icc 1 p, (Real.log 2) ^ r / (Nat.factorial r : ℝ) ≤ 1 := by
          have hfull := Real.sum_le_exp_of_nonneg hlog2.le (p + 1)
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hfull
          have hsplit :
              ∑ r ∈ Finset.range (p + 1), (Real.log 2) ^ r / (Nat.factorial r : ℝ) =
                1 + ∑ r ∈ Finset.Icc 1 p, (Real.log 2) ^ r / (Nat.factorial r : ℝ) := by
            rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < p + 1)]
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            have hset : Finset.Ico 1 (p + 1) = Finset.Icc 1 p := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
            rw [hset]
          linarith
        have hrhs_nn : 0 ≤ γ ^ (n + 1) * M₀ := by positivity
        exact hsum_le.trans (by nlinarith)
  intro n
  have h := hbound (p + n)
  have hexp : p + n + 1 - p = n + 1 := by omega
  rwa [hexp] at h

