-- Prove2me | solution 1 for ProperEqExtensive.Sec5.twoPerPath_not_polymatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:37:30.058384+00:00
-- url     : https://prove2.me/submissions/5a1e0e73-4ede-4925-9aca-5fdf4c942ebb

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

/-- A player with no decision points. -/
abbrev tE : TFDP where
  m := 1
  k := 0
  root := 0
  parent := Fin.elim0
  dec := ![none]
  dec_eq_none_iff := by decide
  actions_nonempty := fun j => j.elim0
  depth := ![0]
  depth_lt := fun _ j => j.elim0

/-- A player with one binary decision. -/
abbrev tB : TFDP where
  m := 3
  k := 1
  root := 0
  parent := ![0]
  dec := ![none, some 0, some 0]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1]
  depth_lt := by decide

abbrev TT : Fin 3 → TFDP
  | 0 => tE
  | 1 => tB
  | 2 => tB

abbrev sq3 : ∀ k : Fin 3, Fin (TT k).m
  | 0 => (0 : Fin 1)
  | 1 => (1 : Fin 3)
  | 2 => (1 : Fin 3)

/-- One leaf, reached through decision points of players 1 and 2 only, paying 1 to player 0. -/
abbrev game3 : EFG where
  n := 3
  T := TT
  terms := [⟨![1, 0, 0], sq3⟩]

abbrev prof (s r : ℝ) : game3.Profile
  | 0 => ![1]
  | 1 => ![1, s, 1 - s]
  | 2 => ![1, r, 1 - r]

lemma prof_mem (s r : ℝ) (hs : s = 0 ∨ s = 1) (hr : r = 0 ∨ r = 1) (k : Fin 3) :
    prof s r k ∈ (game3.T k).seqPoly := by
  have hB : ∀ v : ℝ, (v = 0 ∨ v = 1) → (![1, v, 1 - v] : Fin 3 → ℝ) ∈ tB.seqPoly := by
    intro v hv
    refine ⟨rfl, fun j => ?_, fun σ => ?_⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have : tB.acts 0 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide)]
      simp
    · fin_cases σ <;> simp <;> rcases hv with rfl | rfl <;> norm_num
  match k with
  | 0 => exact ⟨rfl, fun j => j.elim0, fun σ => by fin_cases σ; simp⟩
  | 1 => exact hB s hs
  | 2 => exact hB r hr

lemma U_prof (s r : ℝ) : game3.U 0 (prof s r) = s * r := by
  simp [EFG.U, Fin.prod_univ_three]

theorem twoPerPath_not_polymatrix' :
    ¬ ∀ Γ : EFG, (∀ t ∈ Γ.terms, (Finset.univ.filter (fun k => t.seq k ≠ (Γ.T k).root)).card ≤ 2) →
      Γ.IsPolymatrix := by
  intro H
  have hpath : ∀ t ∈ game3.terms,
      (Finset.univ.filter (fun k => t.seq k ≠ (game3.T k).root)).card ≤ 2 := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    decide
  obtain ⟨A, hA⟩ := H game3 hpath 0
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have key : ∀ s r : ℝ, (s = 0 ∨ s = 1) → (r = 0 ∨ r = 1) →
      s * r = A 1 0 0 + A 1 0 1 * s + A 1 0 2 * (1 - s) +
        (A 2 0 0 + A 2 0 1 * r + A 2 0 2 * (1 - r)) := by
    intro s r hs hr
    have := hA (prof s r) (prof_mem s r hs hr)
    rw [U_prof, herase, Finset.sum_pair (by decide)] at this
    have hp00 : prof s r 0 0 = 1 := rfl
    rw [this]
    simp [Fin.sum_univ_succ, hp00]
    ring
  have h00 := key 0 0 (Or.inl rfl) (Or.inl rfl)
  have h01 := key 0 1 (Or.inl rfl) (Or.inr rfl)
  have h10 := key 1 0 (Or.inr rfl) (Or.inl rfl)
  have h11 := key 1 1 (Or.inr rfl) (Or.inr rfl)
  linarith

end ProperEqExtensive.Sec5

open ProperEqExtensive in
theorem solution :
    ¬ ∀ Γ : EFG, (∀ t ∈ Γ.terms, (Finset.univ.filter (fun k => t.seq k ≠ (Γ.T k).root)).card ≤ 2) →
      Γ.IsPolymatrix :=
  ProperEqExtensive.Sec5.twoPerPath_not_polymatrix'
