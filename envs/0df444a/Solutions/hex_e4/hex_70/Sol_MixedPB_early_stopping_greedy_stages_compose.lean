-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_stages_compose
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:52:22.82434+00:00
-- url     : https://prove2.me/submissions/0d1094ae-3a4f-4ab9-9c9d-d179aff9c706

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace ESChain

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma compose_es (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (S T U : Finset P)
    (h1 : GreedyRun I B₁ .earlyStopping S T) (h2 : GreedyRun I B₂ .earlyStopping T U) :
    GreedyRun I B₂ .earlyStopping S U := by
  induction h1 with
  | stop _ _ => exact h2
  | stop_early _ _ _ _ _ => exact h2
  | step_standard _ _ _ hv _ _ _ => cases hv
  | step_early S T p _ hmax haff _ ih =>
      exact GreedyRun.step_early S U p rfl hmax (haff.trans hB) (ih h2)

lemma run_length (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U : Finset P)
    (h : MixedRun I rs bs S U) : rs.length = bs.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simp [ih]

lemma chain_es (I : Instance n P) (Rs : List (VotingRule n P))
    (hR : ∀ R ∈ Rs, ∀ B S, GreedyRun I B .earlyStopping S (R I B S))
    (G : VotingRule n P) (hG : ∀ B S, GreedyRun I B .earlyStopping S (G I B S))
    (bs : List ℝ) (B : ℝ) (hsched : (bs ++ [B]).Pairwise (· ≤ ·))
    (S U : Finset P) (h : MixedRun I (Rs ++ [G]) (bs ++ [B]) S U) :
    GreedyRun I B .earlyStopping S U := by
  induction Rs generalizing bs S with
  | nil =>
      cases bs with
      | nil =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              cases hrest
              subst hstep
              exact hG B S
      | cons b bs' =>
          have := run_length I _ _ _ _ h
          simp at this
  | cons R Rs' ih =>
      cases bs with
      | nil =>
          have := run_length I _ _ _ _ h
          simp at this
      | cons b bs' =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              rw [List.cons_append, List.pairwise_cons] at hsched
              have hbB : b ≤ B := hsched.1 B (by simp)
              have hT := ih (fun R' hR' => hR R' (by simp [hR'])) bs' hsched.2 T hrest
              subst hstep
              exact compose_es I b B hbB S _ U (hR R (by simp) b S) hT

end ESChain

open ESChain in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Rs : List (VotingRule n P))
    (hR : ∀ R ∈ Rs, ∀ B S, IsGreedyOutcome I .earlyStopping B S (R I B S))
    (G : VotingRule n P) (hG : ∀ B S, IsGreedyOutcome I .earlyStopping B S (G I B S))
    (bs : List ℝ) (B : ℝ) (hsched : (bs ++ [B]).Pairwise (· ≤ ·))
    (P₀ Pstar : Finset P) (h : MixedRun I (Rs ++ [G]) (bs ++ [B]) P₀ Pstar) :
    IsGreedyOutcome I .earlyStopping B P₀ Pstar :=
  chain_es I Rs hR G hG bs B hsched P₀ Pstar h
