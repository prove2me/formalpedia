-- Prove2me | solution 2 for Cycbp.k3_adj_of_walk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:36:10.278061+00:00
-- url     : https://prove2.me/submissions/02dfb5d3-be11-4464-b824-61a115fce04e

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

/-- Split a walk into two pieces of prescribed lengths. -/
theorem k3_walk_split {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (a b : ℕ), p.length = a + b →
      ∃ u, ∃ q : G.Walk x u, ∃ r : G.Walk u y, q.length = a ∧ r.length = b := by
  intro x y p
  induction p with
  | nil => intro a b h; exact ⟨_, Walk.nil, Walk.nil, by simp at h ⊢; omega, by simp at h ⊢; omega⟩
  | @cons x z y hxz q ih =>
    intro a b h
    rcases a with _ | a
    · exact ⟨x, Walk.nil, Walk.cons hxz q, rfl, by simpa using h⟩
    · obtain ⟨u, q1, r1, h1, h2⟩ := ih a b (by simp at h; omega)
      exact ⟨u, Walk.cons hxz q1, r1, by simp [h1], h2⟩

end Cycbp

open Cycbp
open SimpleGraph

/-- A walk of length at most `2^i` in `G` joins vertices adjacent or equal in `proc 3 G i`. -/
theorem solution {V : Type*} (G : SimpleGraph V) (i : ℕ) :
    ∀ {x y : V} (p : G.Walk x y), p.length ≤ 2 ^ i → x = y ∨ (proc 3 G i).Adj x y := by
  induction i with
  | zero =>
    intro x y p hp
    cases p with
    | nil => exact Or.inl rfl
    | cons h q =>
      cases q with
      | nil => exact Or.inr h
      | cons h' q' => simp at hp
  | succ i ih =>
    intro x y p hp
    have key : ∀ {x u y : V}, (x = u ∨ (proc 3 G i).Adj x u) → (u = y ∨ (proc 3 G i).Adj u y) →
        x = y ∨ (proc 3 G (i + 1)).Adj x y := by
      intro x u y h1 h2
      have hm := proc_mono 3 G (Nat.le_succ i)
      rcases h1 with rfl | h1
      · rcases h2 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (hm h2)
      rcases h2 with rfl | h2
      · exact Or.inr (hm h1)
      by_cases hxy : x = y
      · exact Or.inl hxy
      right
      rw [proc_succ]
      refine Or.inr ⟨hxy, Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, by simp⟩
      have hxu : x ≠ u := (proc 3 G i).ne_of_adj h1
      have huy : u ≠ y := (proc 3 G i).ne_of_adj h2
      simp [Walk.cons_isPath_iff, hxu, huy, hxy]
    by_cases hle : p.length ≤ 2 ^ i
    · exact key (ih p hle) (Or.inl rfl)
    · obtain ⟨u, q, r, hq, hr⟩ := k3_walk_split p (2 ^ i) (p.length - 2 ^ i) (by omega)
      have : r.length ≤ 2 ^ i := by rw [pow_succ] at hp; omega
      exact key (ih q (by omega)) (ih r this)
