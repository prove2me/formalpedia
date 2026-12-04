-- Prove2me | solution 1 for FractionalTorusHeatTrace.shortestNonzeroLength_pos_and_le
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T09:33:18.942665+00:00
-- url     : https://prove2.me/submissions/536d5d1c-05ee-4d5a-ba05-8ce01e966d3a

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

open FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < shortestNonzeroLength L ∧
    (∀ v ∈ L, v ≠ 0 → shortestNonzeroLength L ≤ ‖v‖) := by
  have hS_ne : ({ r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖ } : Set ℝ).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hL_zero : (L : Set (EuclideanSpace ℝ (Fin d))) ⊆ {0} := by
      intro v hv
      by_contra hv0
      have hv_mem : ‖v‖ ∈ ({ r : ℝ | ∃ w ∈ L, w ≠ 0 ∧ r = ‖w‖ } : Set ℝ) :=
        ⟨v, hv, by simpa using hv0, rfl⟩
      rw [h_empty] at hv_mem
      exact hv_mem
    have hspan : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin d))) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hx' : x ∈ Submodule.span ℝ ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) :=
        Submodule.span_mono hL_zero hx
      simpa using hx'
    have htop := (inferInstance : IsZLattice ℝ L).span_top
    rw [hspan] at htop
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ : e₀ ≠ 0 := by
      intro h
      have h0 := congrArg (fun f => f ⟨0, hd⟩) h
      simp [e₀] at h0
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [htop]
      trivial
    exact he₀ (by simpa using hmem)
  have hdisc : IsOpen ({(0 : L)} : Set L) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hdisc (0 : L) (by simp)
  have hε_le : ∀ r ∈ ({ r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖ } : Set ℝ), ε ≤ r := by
    rintro r ⟨v, hvL, hv0, rfl⟩
    by_contra hlt
    push Not at hlt
    have hv_in : (⟨v, hvL⟩ : L) ∈ Metric.ball (0 : L) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hlt
    have hv_eq : (⟨v, hvL⟩ : L) ∈ ({(0 : L)} : Set L) := hball hv_in
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero] at hv_eq
    exact hv0 hv_eq
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le hε (le_csInf hS_ne hε_le)
  · intro v hvL hv0
    exact csInf_le ⟨ε, hε_le⟩ ⟨v, hvL, hv0, rfl⟩
