-- Prove2me | solution 1 for FoundationsML.MultiClass.theta_margin_eq_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:29.427861+00:00
-- url     : https://prove2.me/submissions/a4700e69-720a-49b5-97fb-9827148bf6b7

import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2

open FoundationsML.MultiClass

namespace ThetaMin

theorem tme {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (h : X × Y → ℝ) (θ : ℝ) (x : X) (y : Y) :
    (⨅ y' : Y, (h (x, y) - h (x, y') + θ * (if y' = y then 1 else 0)))
        = min θ (MarginFunction h x y) := by
  set S : Set ℝ := (fun y' : Y => h (x, y')) '' {y' : Y | y' ≠ y} with hS
  have hfin : S.Finite := Set.toFinite _
  have hne : S.Nonempty := by
    obtain ⟨z, hz⟩ := exists_ne y
    exact ⟨_, z, hz, rfl⟩
  have hbdd : BddAbove S := hfin.bddAbove
  have hle : ∀ y', y' ≠ y → h (x, y') ≤ sSup S := fun y' hy' => le_csSup hbdd ⟨y', hy', rfl⟩
  obtain ⟨z, hz, hzM⟩ : sSup S ∈ S := hne.csSup_mem hfin
  unfold MarginFunction
  rw [← hS]
  apply le_antisymm
  · apply le_min
    · refine (ciInf_le (Finite.bddBelow_range _) y).trans ?_
      simp
    · refine (ciInf_le (Finite.bddBelow_range _) z).trans ?_
      simp only at hzM
      have hz' : z ≠ y := hz
      simp [hz', hzM]
  · apply le_ciInf
    intro y'
    by_cases hy : y' = y
    · subst hy; simp
    · simp only [hy, if_false, mul_zero, add_zero]
      exact (min_le_right _ _).trans (by linarith [hle y' hy])

end ThetaMin

open ThetaMin in
theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (h : X × Y → ℝ) (θ : ℝ) (x : X) (y : Y) :
    (⨅ y' : Y, (h (x, y) - h (x, y') + θ * (if y' = y then 1 else 0)))
        = min θ (MarginFunction h x y) ∧
    (0 < θ → ((⨅ y' : Y, (h (x, y) - h (x, y') + θ * (if y' = y then 1 else 0))) ≤ 0 ↔
      MarginFunction h x y ≤ 0)) := by
  rw [tme]
  refine ⟨rfl, fun hθ => ?_⟩
  rw [min_le_iff]
  constructor
  · rintro (h1 | h1)
    · exact absurd h1 (not_le.2 hθ)
    · exact h1
  · exact fun h1 => Or.inr h1
