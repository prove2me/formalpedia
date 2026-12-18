-- Prove2me | solution 1 for LearnFairAlloc.kuhn_complete_room_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:35:58.976497+00:00
-- url     : https://prove2.me/submissions/c4dc48dc-c1d8-4ecb-b7b8-4338c50f08fd

import Mathlib
import Theorems.hex_7c.hex_f0.Thm_ContiguousCake597_Approximate_MEM_sperner_path_graph

open ContiguousCake597.Approximate.MEM

theorem solution {d : ℕ} (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (hM : 1 ≤ M)
    (hB : Boundary M lab) : ∃ R : Room d, R.Complete M lab := by
  classical
  obtain ⟨⟨h0v, h0p⟩, hsucc, _hpred, hcomp, _⟩ := sperner_path_graph M lab hM hB
  by_contra hno
  push Not at hno
  -- every valid room has a successor
  have hs : ∀ R : Room d, R.Valid M lab → ∃ R', R.succ M lab = some R' := by
    intro R hR
    cases h : R.succ M lab with
    | none => exact absurd (hcomp R hR h) (hno R)
    | some R' => exact ⟨R', rfl⟩
  -- the walk
  let nxt : {R : Room d // R.Valid M lab} → {R : Room d // R.Valid M lab} := fun R =>
    ⟨(hs R.1 R.2).choose, (hsucc R.1 _ R.2 (hs R.1 R.2).choose_spec).1⟩
  let seq : ℕ → {R : Room d // R.Valid M lab} := fun k => nxt^[k] ⟨R0 d M, h0v⟩
  have hseq_succ : ∀ k, (seq k).1.succ M lab = some (seq (k+1)).1 := by
    intro k
    rw [show seq (k+1) = nxt (seq k) from Function.iterate_succ_apply' _ _ _]
    exact (hs _ (seq k).2).choose_spec
  have hseq_pred : ∀ k, (seq (k+1)).1.pred M lab = some (seq k).1 := by
    intro k
    exact (hsucc _ _ (seq k).2 (hseq_succ k)).2
  have hseq0 : (seq 0).1 = R0 d M := rfl
  have hinj : Function.Injective (fun k => (seq k).1) := by
    intro a b hab
    simp only at hab
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => rfl
      | succ b =>
        exfalso
        have := hseq_pred b
        rw [← hab, hseq0, h0p] at this
        exact absurd this (by simp)
    | succ a ih =>
      cases b with
      | zero =>
        exfalso
        have := hseq_pred a
        rw [hab, hseq0, h0p] at this
        exact absurd this (by simp)
      | succ b =>
        have h1 := hseq_pred a
        have h2 := hseq_pred b
        rw [hab, h2] at h1
        exact congrArg (· + 1) (ih (Option.some.inj h1).symm)
  -- finitely many valid rooms
  have hfin : {R : Room d | R.Valid M lab}.Finite := by
    let f : Fin (d+1) × (Fin d → Fin (M+1)) × Equiv.Perm (Fin d) → Room d :=
      fun p => ⟨p.1.val, fun i => (p.2.1 i).val, p.2.2⟩
    apply (Set.finite_range f).subset
    intro R hR
    obtain ⟨hk, _, hv, _⟩ := hR
    have hx : ∀ i, R.x i ≤ M := by
      intro i
      have := (hv 0 (Nat.zero_le _)).2 i
      simpa [Room.vert] using this
    refine ⟨(⟨R.k, by omega⟩, fun i => ⟨R.x i, by have := hx i; omega⟩, R.π), ?_⟩
    rfl
  exact Set.infinite_of_injective_forall_mem hinj (fun k => (seq k).2) hfin
