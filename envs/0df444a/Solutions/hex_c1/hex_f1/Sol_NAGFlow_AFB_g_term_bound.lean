-- Prove2me | solution 1 for NAGFlow.AFB.g_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:52.171934+00:00
-- url     : https://prove2.me/submissions/446fd0d2-40dc-42f5-91c6-aea2a6cd513b

import Mathlib
import Definitions.hex_e4.hex_4f.Def_NAGFlow_AFB_Setting

open NAGFlow.AFB

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : V → ℝ) (gradh : V → V) (g : V → ℝ) (D Q : Set V) (μ L : ℝ)
    (hprob : IsAFBProblem h gradh g D Q μ L)
    (α γ : ℕ → ℝ) (x y w v : ℕ → V) (hrun : IsAFBRun gradh g D Q μ L α γ x y w v)
    (hx0D : x 0 ∈ D) :
    ∀ k : ℕ, g (x (k + 1)) - g (x k) - α k * (g (v (k + 1)) - g (x (k + 1))) =
        (1 + α k) * g (x (k + 1)) - g (x k) - α k * g (v (k + 1)) ∧
      (1 + α k) * g (x (k + 1)) - g (x k) - α k * g (v (k + 1)) ≤ 0 := by
  have step (k : ℕ) (hx : x k ∈ D) :
      x (k + 1) ∈ D ∧ (1 + α k) * g (x (k + 1)) ≤ g (x k) + α k * g (v (k + 1)) := by
    have ha := hrun.alpha_pos k
    have hd : 0 < 1 + α k := by positivity
    have ha₁ : 0 ≤ 1 / (1 + α k) := by positivity
    have ha₂ : 0 ≤ α k / (1 + α k) := by positivity
    have hsum : 1 / (1 + α k) + α k / (1 + α k) = 1 := by
      rw [← add_div, div_self hd.ne']
    have hcomb : x (k + 1) = (1 / (1 + α k)) • x k + (α k / (1 + α k)) • v (k + 1) := by
      rw [hrun.x_eq k, smul_add, smul_smul, div_mul_eq_mul_div, one_mul]
    have hv := (hrun.v_mem k).2
    constructor
    · rw [hcomb]
      exact hprob.g_convex.1 hx hv ha₁ ha₂ hsum
    · have hg := hprob.g_convex.2 hx hv ha₁ ha₂ hsum
      rw [← hcomb, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, one_mul,
        div_mul_eq_mul_div, ← add_div] at hg
      rw [mul_comm (1 + α k)]
      exact (le_div_iff₀ hd).mp hg
  have hxD : ∀ k : ℕ, x k ∈ D := by
    intro k
    induction k with
    | zero => exact hx0D
    | succ k ih => exact (step k ih).1
  intro k
  constructor
  · ring
  · linarith only [(step k (hxD k)).2]
