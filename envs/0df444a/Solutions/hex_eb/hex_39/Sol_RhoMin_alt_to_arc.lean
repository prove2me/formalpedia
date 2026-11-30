-- Prove2me | solution 1 for RhoMin.alt_to_arc
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:22:19.923566+00:00
-- url     : https://prove2.me/submissions/284edba7-028f-4c99-8ce0-3a8a6fd852b6

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

open RhoMin
variable {n : ℕ}

theorem solution (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) :
    ∀ (l : List (Fin n)) (x : Fin n) (c : Bool), Alt σ c (x :: l) →
      (c = decide (x.val % 2 = 1) → Walk (Arc f) ((x :: l).map Fin.val)) ∧
      (c = !decide (x.val % 2 = 1) → Walk (fun u v => Arc f v u) ((x :: l).map Fin.val))
  | [], x, c, _ => by simp [Walk]
  | y :: l, x, c, h => by
    obtain ⟨hxy, hrest⟩ := h
    have hpy : (y.val % 2 = 1) ↔ ¬ (x.val % 2 = 1) := by
      cases c
      · simp only [Adj, PAdj] at hxy; omega
      · simp only [Adj, VAdj, hf] at hxy
        have := hpar x.val; have := hpar y.val; omega
    have ih := solution σ f hf hpar l y (!c) hrest
    constructor
    · intro hc
      refine ⟨?_, ih.1 (by rw [hc]; rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h0 <;> simp [hpy, h0])⟩
      cases c
      · simp only [Adj, PAdj] at hxy
        exact Or.inl ⟨hxy, by simp at hc; omega⟩
      · simp only [Adj, VAdj, hf] at hxy
        exact Or.inr ⟨hxy, by simp at hc; omega⟩
    · intro hc
      refine ⟨?_, ih.2 (by rw [hc]; rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h0 <;> simp [hpy, h0])⟩
      cases c
      · simp only [Adj, PAdj] at hxy
        exact Or.inl ⟨by unfold PN; omega, by simp at hc; omega⟩
      · simp only [Adj, VAdj, hf] at hxy
        exact Or.inr ⟨by unfold VN; omega, by simp at hc; omega⟩
