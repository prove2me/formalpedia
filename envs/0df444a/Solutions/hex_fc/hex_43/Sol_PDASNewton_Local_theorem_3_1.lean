-- Prove2me | solution 1 for PDASNewton.Local.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T22:21:19.948907+00:00
-- url     : https://prove2.me/submissions/666f8849-d143-45da-9954-0aa8d6ebba11

import Mathlib
import Definitions.hex_cf.hex_cc.Def_RobinsonSR_Schur_Setting
import Definitions.hex_60.hex_50.Def_PDASNewton_Local_Setting
import Theorems.hex_49.hex_00.Thm_PDASNewton_Local_theorem_1_1
import Theorems.hex_aa.hex_e1.Thm_PDASNewton_Local_F_slantly_differentiable
import Theorems.hex_a8.hex_b6.Thm_PDASNewton_Local_GF_invertible_bounded
import Theorems.hex_54.hex_c7.Thm_PDASNewton_Local_newton_step_iff_step

open PDASNewton.Local

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : RobinsonSR.Schur.IsPMatrix A)
    (f ψ : Fin n → ℝ) (c : ℝ) (hc : 0 < c) (ystar lamstar : Fin n → ℝ)
    (hsol : IsSolution A f ψ c ystar lamstar) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y lam : ℕ → Fin n → ℝ, IsRun A f ψ c y lam →
      ‖(y 0, lam 0) - (ystar, lamstar)‖ < ρ →
      ConvergesSuperlinearly (fun k => (y k, lam k)) (ystar, lamstar) := by
  have hF : Fmap A f ψ c (ystar, lamstar) = 0 := by
    obtain ⟨h1, h2⟩ := hsol
    refine Prod.ext ?_ ?_
    · simp [Fmap, h1]
    · funext i; simpa [Fmap] using h2 i
  obtain ⟨M, hM⟩ := GF_invertible_bounded A hA ψ c hc
  obtain ⟨ρ, hρ, h⟩ := theorem_1_1 (Fmap A f ψ c) (GF A ψ c) Set.univ (ystar, lamstar)
    isOpen_univ (Set.mem_univ _) hF (F_slantly_differentiable A f ψ c hc)
    ⟨M, fun x _ => hM x⟩
  refine ⟨ρ, hρ, fun y lam hrun h0 => h _ h0 fun k => ?_⟩
  exact (newton_step_iff_step A f ψ c hc (y k) (lam k) (y (k + 1)) (lam (k + 1))).2 (hrun k)
