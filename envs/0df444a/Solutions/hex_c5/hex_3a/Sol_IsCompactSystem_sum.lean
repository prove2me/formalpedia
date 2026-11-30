-- Prove2me | solution 1 for IsCompactSystem.sum
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:22:32.844295+00:00
-- url     : https://prove2.me/submissions/f601823e-f5e3-4cd6-806d-9ff27fdd70a8

import Mathlib

-- Backported source declarations from Mathlib at 6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b.
-- Mathlib is distributed under Apache-2.0; original source retained separately.

open Set
open IsCompactSystem
variable {α : Type*} {S : Set (Set α)}

set_option autoImplicit false


theorem solution {β : Type*} {T : Set (Set β)}
    (hS : IsCompactSystem S) (hT : IsCompactSystem T) :
    IsCompactSystem {u | Sum.inl ⁻¹' u ∈ S ∧ Sum.inr ⁻¹' u ∈ T} := by
  intro C hC hInter
  have hinl : ∀ i, Sum.inl ⁻¹' C i ∈ S := fun i => (hC i).1
  have hinr : ∀ i, Sum.inr ⁻¹' C i ∈ T := fun i => (hC i).2
  have hinl0 : ⋂ i, Sum.inl ⁻¹' C i = ∅ := by
    rw [← Set.preimage_iInter, hInter]
    simp
  have hinr0 : ⋂ i, Sum.inr ⁻¹' C i = ∅ := by
    rw [← Set.preimage_iInter, hInter]
    simp
  obtain ⟨n1, h1⟩ := hS (fun i => Sum.inl ⁻¹' C i) hinl hinl0
  obtain ⟨n2, h2⟩ := hT (fun i => Sum.inr ⁻¹' C i) hinr hinr0
  refine ⟨max n1 n2, ?_⟩
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨u, hu⟩
  cases u with
  | inl a =>
    have ha : a ∈ dissipate (fun i => Sum.inl ⁻¹' C i) n1 := by
      simp only [dissipate, mem_iInter]
      intro i hi
      have hi' : i ≤ max n1 n2 := le_trans hi (le_max_left n1 n2)
      exact (mem_iInter.mp (mem_iInter.mp hu i) hi')
    rw [h1] at ha
    exact ha
  | inr b =>
    have hb : b ∈ dissipate (fun i => Sum.inr ⁻¹' C i) n2 := by
      simp only [dissipate, mem_iInter]
      intro i hi
      have hi' : i ≤ max n1 n2 := le_trans hi (le_max_right n1 n2)
      exact (mem_iInter.mp (mem_iInter.mp hu i) hi')
    rw [h2] at hb
    exact hb

