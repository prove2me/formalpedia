-- Prove2me | solution 1 for GirthBethe.Sharp.matchZ_law_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:57:43.420426+00:00
-- url     : https://prove2.me/submissions/b5050c68-a30d-4b8f-86c8-e53504a8236f

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset GirthBethe.Sharp

namespace GBx_INF1

variable {L R : Type*} [DecidableEq R]

theorem matchZ_iff {E : Finset (L × R)} (v : L ⊕ R) (e : IncEdge E v) (σ : PerfMatching E) :
    matchZ v σ = e ↔ edgeInd e.1 σ = true := by
  rcases e with ⟨⟨⟨a, b⟩, he⟩, hinc⟩
  cases v with
  | inl u =>
    simp only [Inc] at hinc
    subst hinc
    simp only [matchZ, edgeInd, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg (fun x : IncEdge E (Sum.inl a) => x.1.1.2) h
      simpa using this
    · intro h
      apply Subtype.ext; apply Subtype.ext
      simp [h]
  | inr w =>
    simp only [Inc] at hinc
    subst hinc
    simp only [matchZ, edgeInd, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg (fun x : IncEdge E (Sum.inr b) => x.1.1.1) h
      simp only at this
      rw [← this]; simp
    · intro h
      apply Subtype.ext; apply Subtype.ext
      simp only [Prod.mk.injEq, and_true]
      rw [← h]; simp

end GBx_INF1

open GBx_INF1 in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (v : L ⊕ R) (u : L) (w : R) :
    law μ (matchZ v) = localVec (edgeMarg μ) v ∧
      condLaw μ (matchZ v) (matchX u) w = localVec (condMarg μ u w) v := by
  have h1 : law μ (matchZ v) = localVec (edgeMarg μ) v := by
    funext e
    simp only [law, localVec, edgeMarg]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have := matchZ_iff v e σ
    split_ifs <;> first | rfl | (exfalso; tauto)
  refine ⟨h1, ?_⟩
  funext e
  simp only [condLaw, localVec, condMarg]
  split_ifs with h
  · rw [h1]; rfl
  · dsimp only
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have := matchZ_iff v e σ
    split_ifs <;> first | rfl | (exfalso; tauto)
