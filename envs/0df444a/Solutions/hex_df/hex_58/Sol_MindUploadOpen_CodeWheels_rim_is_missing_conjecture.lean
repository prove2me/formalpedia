-- Prove2me | solution 1 for MindUploadOpen.CodeWheels.rim_is_missing_conjecture
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:16.965864+00:00
-- url     : https://prove2.me/submissions/f29cfd64-adf6-4783-b2c0-b3d62fbddc77

import Definitions.hex_64.hex_d5.Def_MOP_CodeWheels

open MindUploadOpen.ConvexCodes MindUploadOpen.GoodCoverPaths MindUploadOpen.CodeWheels

namespace RimCounter

def C0 : Code 6 := {∅, {0,1,2}, {3}, {0,3,4}, {0,3,5}}

lemma code_pt {n d : ℕ} (U : Fin n → Set (Space d)) (C : Code n) (hU : codeOf U = C)
    (x : Space d) : ∃ S ∈ C, ∀ i, x ∈ U i ↔ i ∈ S := by
  classical
  refine ⟨Finset.univ.filter (fun i => x ∈ U i), ?_, fun i => by simp⟩
  rw [← hU]; exact ⟨x, fun i => by simp⟩

lemma key {d : ℕ} (U : Fin 6 → Set (Space d)) (hU : codeOf U = C0) (x : Space d) :
    ∃ S : Finset (Fin 6), (S = ∅ ∨ S = {0,1,2} ∨ S = {3} ∨ S = {0,3,4} ∨ S = {0,3,5}) ∧
      ∀ i, x ∈ U i ↔ i ∈ S := by
  obtain ⟨S, hS, h⟩ := code_pt U C0 hU x
  refine ⟨S, ?_, h⟩
  simpa [C0] using hS

lemma wheel_C0 : Wheel C0 {0} {1} {2} {3} := by
  intro d hd U hUo hU
  have reg : ∀ (s : Finset (Fin 6)) x, x ∈ region U s ↔ ∀ i ∈ s, x ∈ U i :=
    fun _ _ => Iff.rfl
  have hw : ∀ c ∈ C0, ∃ x : Space d, ∀ i, x ∈ U i ↔ i ∈ c := by
    intro c hc; rw [← hU] at hc; exact hc
  simp only [WheelIn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨S, hS, h⟩ := key U hU x
    simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, h]
    rcases hS with rfl|rfl|rfl|rfl|rfl <;> decide
  · ext x
    obtain ⟨S, hS, h⟩ := key U hU x
    simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, h]
    rcases hS with rfl|rfl|rfl|rfl|rfl <;> decide
  · ext x
    obtain ⟨S, hS, h⟩ := key U hU x
    simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, h]
    rcases hS with rfl|rfl|rfl|rfl|rfl <;> decide
  · obtain ⟨x, hx⟩ := hw {0,1,2} (by simp [C0])
    refine ⟨x, ?_⟩
    simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, hx]
    decide
  · ext x
    obtain ⟨S, hS, h⟩ := key U hU x
    simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, h,
      Set.mem_empty_iff_false, iff_false]
    rcases hS with rfl|rfl|rfl|rfl|rfl <;> decide
  · rintro ⟨_, hAD, _, _⟩
    exfalso
    obtain ⟨p, hp⟩ := hw {0,3,4} (by simp [C0])
    obtain ⟨q, hq⟩ := hw {0,3,5} (by simp [C0])
    have hpre := hAD.isPreconnected
    obtain ⟨x, hxs, hx4, hx5⟩ := hpre (U 4) (U 5) (hUo 4) (hUo 5)
      (by
        intro y hy
        obtain ⟨S, hS, h⟩ := key U hU y
        simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, h] at hy
        simp only [Set.mem_union, h]
        rcases hS with rfl|rfl|rfl|rfl|rfl <;> revert hy <;> decide)
      ⟨p, by simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, hp]; decide⟩
      ⟨q, by simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, hq]; decide⟩
    obtain ⟨S, hS, h⟩ := key U hU x
    simp only [Set.mem_inter_iff, reg, Finset.mem_singleton, forall_eq, h] at hxs hx4 hx5
    rcases hS with rfl|rfl|rfl|rfl|rfl <;> revert hxs hx4 hx5 <;> decide

end RimCounter

theorem solution : ¬ (∀ (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (s₁ s₂ s₃ t : Finset (Fin n))
    (h : MindUploadOpen.CodeWheels.Wheel C s₁ s₂ s₃ t),
    t ∉ C) := by
  intro H
  exact H 6 RimCounter.C0 (by simp [RimCounter.C0]) {0} {1} {2} {3} RimCounter.wheel_C0
    (by simp [RimCounter.C0])
