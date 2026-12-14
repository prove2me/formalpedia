-- Prove2me | solution 1 for PDASNewton.NormCone.sign_facts
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:06.096948+00:00
-- url     : https://prove2.me/submissions/79b10fdf-ca54-4bc6-9b5e-c0c6e97d63be

import Mathlib
import Definitions.hex_cf.hex_cc.Def_RobinsonSR_Schur_Setting
import Definitions.hex_eb.hex_1e.Def_PDASNewton_NormCone_Setting

open Filter Topology Matrix

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ)
    (hc : 0 < c) (y lam : ℕ → Fin n → ℝ) (hrun : PDASNewton.Local.IsRun A f ψ c y lam) :
    ∀ k, 1 ≤ k →
      (∀ i ∉ PDASNewton.Local.activeSet c ψ (y k) (lam k), lam k i ≤ 0) ∧
      (∀ i ∈ PDASNewton.Local.activeSet c ψ (y k) (lam k), ψ i ≤ y k i) := by
  intro k hk
  rcases k with _ | k
  · exact (Nat.not_succ_le_zero 0 hk).elim
  have hcomp (i : Fin n) : y (k + 1) i = ψ i ∨ lam (k + 1) i = 0 := by
    rcases lt_or_ge 0 (lam k i + c * (y k i - ψ i)) with h | h
    · exact Or.inl ((hrun k).2.1 i h)
    · exact Or.inr ((hrun k).2.2 i h)
  constructor
  · intro i hi
    rcases hcomp i with hy | hl
    · simpa [PDASNewton.Local.activeSet, hy] using hi
    · exact hl.le
  · intro i hi
    rcases hcomp i with hy | hl
    · exact hy.ge
    · have hpos := (Finset.mem_filter.mp hi).2
      rw [hl, zero_add] at hpos
      exact (sub_pos.mp (pos_of_mul_pos_right hpos hc.le)).le
