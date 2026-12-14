-- Prove2me | solution 1 for BuenoPerez2026.lap_add_compl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:06:06.708486+00:00
-- url     : https://prove2.me/submissions/79ca6e37-37d4-4861-9993-52b2189d9c69

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    have hd := G.degree_compl i
    have hlt := G.degree_lt_card_verts i
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hd] at hlt ⊢
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h, SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.Adj i j <;> simp [hadj, h]


