-- Prove2me | solution 1 for Kozyakin2026.segProd_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:27:13.428855+00:00
-- url     : https://prove2.me/submissions/f162c778-07c7-4013-9787-d6c9c271c0d2

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (A : ℕ → Matrix (Fin N) (Fin M) 𝕜)
    (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (m l j : ℕ) :
    segProd A B m (l + j) = segProd A B (m + l) j * segProd A B m l := by
  induction j with
  | zero => simp [segProd]
  | succ j ih =>
    show segProd A B m ((l + j) + 1) = segProd A B (m + l) (j + 1) * segProd A B m l
    rw [segProd, segProd, ih, Nat.add_assoc m l j]
    simp only [Matrix.mul_assoc]


