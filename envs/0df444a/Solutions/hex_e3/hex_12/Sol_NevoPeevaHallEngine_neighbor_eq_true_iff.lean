-- Prove2me | solution 1 for NevoPeevaHallEngine.neighbor_eq_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:54:45.583479+00:00
-- url     : https://prove2.me/submissions/ebfed740-18f4-4115-9e15-c1b250d0c857

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_e0.hex_ec.Thm_NevoPeevaHallEngine_anyFin_eq_true_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = true ↔ ∃ u : Fin n, X u = true ∧ G.adj u v = true := by
  unfold neighbor
  rw [anyFin_eq_true_iff]
  constructor
  · rintro ⟨u, hu⟩; simp only [Bool.and_eq_true] at hu; exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩; exact ⟨u, by simp [hu]⟩
