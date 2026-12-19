-- Prove2me | solution 1 for ChoresWMMS.multiscale_fractional_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:57:27.103904+00:00
-- url     : https://prove2.me/submissions/945f7db0-7c98-4a5f-b4eb-6400d4418403

import Theorems.hex_8c.hex_d9.Thm_ChoresWMMS_fractional_assignment_duality
import Theorems.hex_f5.hex_e8.Thm_ChoresWMMS_multiscale_dual_bound

open Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) :
    ∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ρ * w i < c i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧
      ∀ i, ∑ h, c i h * x i h ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) * w i := by
  classical
  have hρ0 : 0 < ρ := by linarith
  have hκ : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
    have h1 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρr
    have h2 : 1 / ρ ≤ (1 + Real.log ρ) / ρ :=
      div_le_div_of_nonneg_right (by linarith [Real.log_pos hρ]) hρ0.le
    linarith
  set β := (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) with hβ
  set elig : N → M → Prop := fun i h => c i h ≤ ρ * w i
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N)) w
  have hel : ∀ h, ∃ i, elig i h := by
    intro h
    refine ⟨imax, ?_⟩
    obtain ⟨B, hB⟩ := hpack imax
    have h1 : c imax h ≤ ∑ h' ∈ univ.filter (fun h' => B h' = B h), c imax h' :=
      single_le_sum (f := fun h => c imax h) (fun h _ => hc imax h) (by simp)
    have h2 : w (B h) ≤ w imax := by
      rw [← himax]; exact Finset.le_sup' w (Finset.mem_univ _)
    show c imax h ≤ ρ * w imax
    nlinarith [hB (B h), hw imax]
  have hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i := by
    intro lam hlam p hp hd
    have hm := ChoresWMMS.multiscale_dual_bound w hw c hc hpack ρ r hρ hρr lam hlam p hp hd
    rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  obtain ⟨x, hx0, hxel, hx1, hxload⟩ := ChoresWMMS.fractional_assignment_duality w c elig hel β hdual hc
  exact ⟨x, hx0, fun i h hlt => hxel i h (fun hle => absurd hle (not_le.mpr hlt)), hx1, hxload⟩
