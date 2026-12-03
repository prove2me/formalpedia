-- Prove2me | solution 1 for CFLOutliers.warm_start_descent
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:09.663836+00:00
-- url     : https://prove2.me/submissions/afee0181-5d6a-41f0-bccd-f561c8ef1abb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_d6.hex_3a.Def_CFLOutliers_LocalRun
import Theorems.hex_af.hex_78.Thm_CFLOutliers_certificates_upper_bound
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open CFLOutliers Finset

private lemma p2m1072_phi_eq_star {I : Inst} (lam : ℝ) (S : Sol I)
    (hS : PenaltyOptimal lam S) :
    Phi lam S = PhiStar I lam S.openSet := by
  classical
  have hmem : S.σ ∈ feasAssign I S.openSet := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1.1, hS.1.2⟩
  have hmin :
      (feasAssign I S.openSet).inf'
        ⟨_, reject_all_mem_feasAssign I S.openSet⟩ (penCost I lam) =
        penCost I lam S.σ := by
    apply le_antisymm
    · exact Finset.inf'_le (penCost I lam) hmem
    · apply Finset.le_inf'
      intro σ hσ
      obtain ⟨_, hinto, hcap⟩ := Finset.mem_filter.mp hσ
      exact hS.2 σ hinto hcap
  unfold PhiStar
  rw [hmin]
  simp only [Phi, cost, cf, cs, rej, penCost, add_assoc]

private lemma p2m1072_optimal_initial {I : Inst} (lam : ℝ) (S0 S : Sol I)
    (h0 : S0.CapFeasible) (hS : PenaltyOptimal lam S)
    (hopen : S.openSet = S0.openSet) :
    Phi lam S ≤ Phi lam S0 := by
  have h := hS.2 S0.σ (by simpa [hopen] using h0.1) h0.2
  simp only [Phi, cost, cf, cs, rej, penCost] at *
  rw [hopen]
  linarith

private lemma p2m1072_step_descent (I : Inst) (hI : I.Std)
    (lam τ : ℝ) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (S S' : Sol I) (hS : S.CapFeasible)
    (hstep : LocalStep lam τ S S') :
    Phi lam S' ≤ Phi lam S := by
  rcases hstep with ⟨hmove, hopt⟩
  have heq := p2m1072_phi_eq_star lam S' hopt
  rcases hmove with hAdd | hOpen | hClose
  · rcases hAdd with ⟨t, hclosed, hchange, hopen⟩
    rw [hopen] at heq
    unfold addChange at hchange
    linarith
  · rcases hOpen with ⟨t, K, hadm, hchange, hopen⟩
    have hbound :=
      (CFLOutliers.certificates_upper_bound I hI lam hlam S hS).1 t K hadm
    rw [hopen] at heq
    linarith
  · rcases hClose with ⟨s, T, a, hadm, hchange, hopen⟩
    have hbound :=
      (CFLOutliers.certificates_upper_bound I hI lam hlam S hS).2 s T a hadm
    rw [hopen] at heq
    linarith

theorem solution (I : Inst) (hI : I.Std) (lam τ : ℝ) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (S0 S : Sol I) (N : ℕ) (h0 : S0.CapFeasible) (hrun : LocalRun lam τ S0 S N) :
    Phi lam S ≤ Phi lam S0 := by
  rcases hrun with ⟨seq, hopen, hopt, hsteps, hlast, hterminal⟩
  have hseq : ∀ k : ℕ, k ≤ N →
      PenaltyOptimal lam (seq k) ∧ Phi lam (seq k) ≤ Phi lam S0 := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨hopt, p2m1072_optimal_initial lam S0 (seq 0) h0 hopt hopen⟩
    | succ k ih =>
        intro hk
        have hkN : k < N := by omega
        have hprev := ih (by omega)
        have hstep := hsteps k hkN
        exact ⟨hstep.2,
          (p2m1072_step_descent I hI lam τ hlam hτ
            (seq k) (seq (k + 1)) hprev.1.1 hstep).trans hprev.2⟩
  simpa [hlast] using (hseq N (le_refl N)).2
