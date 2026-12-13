-- Prove2me | solution 1 for KLP2012.Bridges.ceilingGridIndex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:49:54.269469+00:00
-- url     : https://prove2.me/submissions/0473a6e0-84b6-40e3-ade4-613c9a6f2030

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → ℝ≥0) (hu : Monotone u) (n : ℕ) (θ : Ω → ℝ≥0)
    (hθ : Measurable θ) (hT : ∀ ω,θ ω≤u n) :
    ∃ k : Ω → ℕ, Measurable k ∧ (∀ ω,k ω ≤n ∧ θ ω≤u (k ω)) ∧
      (∀ i ω,i<k ω ↔ u i<θ ω) := by
  let ex (ω : Ω) : ∃ j,θ ω≤u j := ⟨n,hT ω⟩
  let k (ω : Ω) := Nat.find (ex ω)
  have hSpec (ω : Ω) : θ ω≤u (k ω) := Nat.find_spec (ex ω)
  have hBound (ω : Ω) : k ω≤n := Nat.find_min' (ex ω) (hT ω)
  have hI (i : ℕ) (ω : Ω) : i<k ω ↔ u i<θ ω := by
    constructor
    · intro h
      exact lt_of_not_ge (Nat.find_min (ex ω) h)
    · intro h
      by_contra! h'
      exact h.not_ge ((hSpec ω).trans (hu h'))
  have hE (j : ℕ) : MeasurableSet {ω : Ω | k ω=j} := by
    have e : {ω : Ω | k ω=j} =
        {ω | θ ω≤u j} ∩ ⋂ i : Fin j,{ω | u (i:ℕ)<θ ω} := by
      ext ω
      simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
      constructor
      · intro h
        refine ⟨h ▸ hSpec ω,?_⟩
        intro i
        exact (hI i ω).1 (h.symm ▸ i.2)
      · rintro ⟨h,hh⟩
        have h' := Nat.find_min' (ex ω) h
        apply le_antisymm h'
        by_contra! H
        have hbad := hh ⟨k ω,H⟩
        exact hbad.not_ge (hSpec ω)
    rw [e]
    exact (measurableSet_le hθ measurable_const).inter (MeasurableSet.iInter (fun _=>measurableSet_lt measurable_const hθ))
  have hKm : Measurable k := by
    intro S _
    have e : k⁻¹' S = ⋃ j : S,{ω : Ω | k ω=(j:ℕ)} := by
      ext ω
      simp only [mem_preimage,mem_iUnion,mem_setOf_eq]
      constructor
      · intro h; exact ⟨⟨k ω,h⟩,rfl⟩
      · rintro ⟨j,H⟩; exact H.symm ▸ j.2
    rw [e]
    exact MeasurableSet.iUnion (fun j=>hE j)
  exact ⟨k,hKm,fun ω=>⟨hBound ω,hSpec ω⟩,hI⟩
