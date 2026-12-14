-- Prove2me | solution 1 for ProjSchedTW.Temporal.exists_integral_time_optimal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:32:50.902362+00:00
-- url     : https://prove2.me/submissions/d0f46cc2-7f83-447d-9e63-8074747f1be7

import Mathlib
import Definitions.hex_24.hex_64.Def_ProjSchedTW_Temporal_Project
set_option autoImplicit false
namespace ProjSchedTW.Temporal

theorem main {n : ℕ} (P : Project n)
    (hST : ∃ S : Fin (n + 2) → ℝ, IsTimeFeasible P.N S) :
    ∃ S : Fin (n + 2) → ℝ, IsTimeOptimal P.N S ∧ ∀ i, ∃ z : ℤ, S i = z := by
  obtain ⟨S0, hS0⟩ := hST
  let F : Set (Fin (n + 2) → ℝ) := {S | IsTimeFeasible P.N S}
  have hne : ∀ i, ((fun S : Fin (n + 2) → ℝ => S i) '' F).Nonempty :=
    fun i => ⟨S0 i, S0, hS0, rfl⟩
  have hlb : ∀ i, ∀ y ∈ ((fun S : Fin (n + 2) → ℝ => S i) '' F), (0:ℝ) ≤ y := by
    rintro i y ⟨S, hS, rfl⟩
    exact hS.1.2 i
  let T : Fin (n + 2) → ℝ := fun i => sInf ((fun S : Fin (n + 2) → ℝ => S i) '' F)
  have hTle : ∀ S ∈ F, ∀ i, T i ≤ S i := fun S hS i =>
    csInf_le ⟨0, hlb i⟩ ⟨S, hS, rfl⟩
  have hT0 : ∀ i, 0 ≤ T i := fun i => le_csInf (hne i) (hlb i)
  have hTz : T 0 = 0 := by
    apply le_antisymm
    · have := hTle S0 hS0 0
      rw [hS0.1.1] at this; exact this
    · exact hT0 0
  have hTarc : ∀ e ∈ P.N.E, (P.N.δ e.1 e.2 : ℝ) ≤ T e.2 - T e.1 := by
    intro e he
    have : T e.1 + (P.N.δ e.1 e.2 : ℝ) ≤ T e.2 := by
      apply le_csInf (hne e.2)
      rintro y ⟨S, hS, rfl⟩
      have h1 := hS.2 e he
      have h2 := hTle S hS e.1
      linarith
    linarith
  refine ⟨fun i => ((⌊T i⌋ : ℤ) : ℝ), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun i => ⟨_, rfl⟩⟩
  · simp [hTz]
  · intro i
    have : (0:ℤ) ≤ ⌊T i⌋ := Int.floor_nonneg.mpr (hT0 i)
    show (0:ℝ) ≤ ((⌊T i⌋ : ℤ) : ℝ)
    exact_mod_cast this
  · intro e he
    have h := hTarc e he
    have : ⌊T e.1⌋ + P.N.δ e.1 e.2 ≤ ⌊T e.2⌋ := by
      rw [Int.le_floor]
      push_cast
      have := Int.floor_le (T e.1)
      linarith
    have h2 : ((⌊T e.1⌋ + P.N.δ e.1 e.2 : ℤ) : ℝ) ≤ ((⌊T e.2⌋ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  · intro S' hS'
    have := Int.floor_le (T (Fin.last (n + 1)))
    have := hTle S' hS' (Fin.last (n + 1))
    simp only
    linarith
end ProjSchedTW.Temporal

theorem solution {n : ℕ} (P : ProjSchedTW.Temporal.Project n)
    (hST : ∃ S : Fin (n + 2) → ℝ, ProjSchedTW.Temporal.IsTimeFeasible P.N S) :
    ∃ S : Fin (n + 2) → ℝ, ProjSchedTW.Temporal.IsTimeOptimal P.N S ∧ ∀ i, ∃ z : ℤ, S i = z :=
  ProjSchedTW.Temporal.main P hST
