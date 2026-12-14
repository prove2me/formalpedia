-- Prove2me | solution 1 for BuenoPerez2026.quad_compl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:07:10.662335+00:00
-- url     : https://prove2.me/submissions/57ae77f4-7163-4870-a669-f4bc69c73c9c

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ)
    (hx : ∑ i, x i = 0) :
    x ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ x) = n * (x ⬝ᵥ x) - x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  have hadd : G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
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
  have hc := eq_sub_of_add_eq' hadd
  have hJx : (Matrix.of (fun _ _ => (1:ℝ)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, hx]
  rw [hc, sub_mulVec, sub_mulVec, hJx, smul_mulVec, one_mulVec]
  simp [dotProduct_sub, dotProduct_smul]


