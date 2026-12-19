-- Prove2me | solution 1 for AutobidInapprox.thm49_welfare_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:55.888099+00:00
-- url     : https://prove2.me/submissions/50bbf07f-eed0-4961-be57-3716f59f2df7

import Mathlib
import Theorems.hex_1a.hex_42.Thm_AutobidInapprox_clause_welfare_sum

open AutobidInapprox

theorem solution {C : Type} [Fintype C] (ε δ' M η D : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hε : 0 ≤ ε) (hM : 0 < M) (hD : 0 < D) (hη : η = ε * Fintype.card C / D)
    (xbar : C → ℝ) (hx1 : ∀ c, xbar c ≤ 1) (Ts : Finset ℕ) (hTsT : (Ts.card : ℝ) ≤ T)
    (ind : ℕ → C → ℝ) (OPT : ℝ) (hOPT : 0 ≤ OPT) (hsound : ∀ t ∈ Ts, ∑ c, ind t c ≤ OPT)
    (h19 : ∀ c, 1 - (1 / (T : ℝ)) * ∑ t ∈ Ts, ind t c - δ' ≤ xbar c)
    (avgWel : ℝ)
    (hwel : avgWel ≤ η * D + ∑ c, ((1 + ε) + (1 - xbar c) + xbar c * ((1 + ε) / M))) :
    avgWel ≤ ε * Fintype.card C + Fintype.card C * (1 + ε + δ' + (1 + ε) / M) + OPT := by
  set h : C → ℝ := fun c => (1 / (T : ℝ)) * ∑ t ∈ Ts, ind t c with hdef
  have hcl := clause_welfare_sum ε δ' M xbar h (by linarith) hM hx1 (fun c => h19 c)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsumh : ∑ c, h c ≤ OPT := by
    have hswap : ∑ c, h c = (1 / (T : ℝ)) * ∑ t ∈ Ts, ∑ c, ind t c := by
      simp only [hdef]; rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap, one_div, inv_mul_le_iff₀ hT0]
    calc ∑ t ∈ Ts, ∑ c, ind t c ≤ ∑ _t ∈ Ts, OPT := Finset.sum_le_sum hsound
      _ = Ts.card * OPT := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T * OPT := mul_le_mul_of_nonneg_right hTsT hOPT
  have hηD : η * D = ε * Fintype.card C := by rw [hη]; field_simp
  linarith
