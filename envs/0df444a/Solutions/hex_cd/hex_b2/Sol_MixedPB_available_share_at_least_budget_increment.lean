-- Prove2me | solution 1 for MixedPB.available_share_at_least_budget_increment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:06:48.036868+00:00
-- url     : https://prove2.me/submissions/9c1d9784-c22e-433b-83ba-92fe2aec706d

import Theorems.hex_4c.hex_90.Thm_MixedPB_mixed_stage_nested
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace AvailInc

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_length (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U : Finset P)
    (h : MixedRun I rs bs S U) : rs.length = bs.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simp [ih]

lemma run_det (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U U' : Finset P)
    (h : MixedRun I rs bs S U) (h' : MixedRun I rs bs S U') : U = U' := by
  induction h generalizing U' with
  | nil _ => cases h'; rfl
  | cons R B rs bs S T U hstep hrest ih =>
      cases h' with
      | cons _ _ _ _ _ T' _ hstep' hrest' =>
          subst hstep; subst hstep'; exact ih U' hrest'

lemma run_split (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (bs₁ bs₂ : List ℝ)
    (hlen : rs₁.length = bs₁.length) (S U : Finset P)
    (h : MixedRun I (rs₁ ++ rs₂) (bs₁ ++ bs₂) S U) :
    ∃ M, MixedRun I rs₁ bs₁ S M ∧ MixedRun I rs₂ bs₂ M U := by
  induction rs₁ generalizing bs₁ S with
  | nil =>
      cases bs₁ with
      | nil => exact ⟨S, MixedRun.nil S, by simpa using h⟩
      | cons _ _ => simp at hlen
  | cons R rs ih =>
      cases bs₁ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.cons_append] at h
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              obtain ⟨M, h1, h2⟩ := ih bs (by simpa using hlen) T hrest
              exact ⟨M, MixedRun.cons R b rs bs S T M hstep h1, h2⟩

end AvailInc

open AvailInc in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (R' R : VotingRule n P)
    (bs₁ bs₂ : List ℝ) (B' B : ℝ) (P₀ Pstar pre : Finset P) (α : ℝ)
    (h : IsMixedExecution I (rs₁ ++ R' :: R :: rs₂) (bs₁ ++ B' :: B :: bs₂) P₀ Pstar)
    (hpre : MixedRun I (rs₁ ++ [R']) (bs₁ ++ [B']) P₀ pre)
    (hα : AvailableShare I B pre α) :
    (B - B') / I.budget ≤ α ∧ α ≤ B / I.budget := by
  have hlen1 : (rs₁ ++ [R']).length = (bs₁ ++ [B']).length := run_length I _ _ _ _ hpre
  have hlen0 : rs₁.length = bs₁.length := by simpa using hlen1
  have hrun : MixedRun I ((rs₁ ++ [R']) ++ R :: rs₂) ((bs₁ ++ [B']) ++ B :: bs₂) P₀ Pstar := by
    simpa using h.2.2.2.2
  obtain ⟨M, hM1, hM2⟩ := run_split I _ _ _ _ hlen1 P₀ Pstar hrun
  have hMpre : M = pre := run_det I _ _ _ _ _ hM1 hpre
  subst hMpre
  obtain ⟨X, hX1, hX2⟩ := run_split I rs₁ [R'] bs₁ [B'] hlen0 P₀ M hM1
  have hpost : M = R' I B' X := by
    cases hX2 with
    | cons _ _ _ _ _ T _ hstep hrest => cases hrest; exact hstep
  have hs : HasStage I (rs₁ ++ R' :: R :: rs₂) (bs₁ ++ B' :: B :: bs₂) P₀ Pstar R' B' X M :=
    ⟨rs₁, R :: rs₂, bs₁, B :: bs₂, rfl, rfl, hX1, hpost, hM2⟩
  have hcost : costSet I M ≤ B' := (mixed_stage_nested I _ _ _ _ _ _ _ _ h hs).2.2.2.2
  have hnn : 0 ≤ costSet I M := Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  have hb := I.budget_pos
  rw [hα]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hb.le
  · exact div_le_div_of_nonneg_right (by linarith) hb.le
