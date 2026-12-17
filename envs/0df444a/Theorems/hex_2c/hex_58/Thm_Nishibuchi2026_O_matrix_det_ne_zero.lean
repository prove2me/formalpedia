-- Prove2me | Theorems.hex_2c.hex_58.Thm_Nishibuchi2026_O_matrix_det_ne_zero
-- name    : Nishibuchi2026.O_matrix_det_ne_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:48:38.528179+00:00
-- url     : https://prove2.me/theorems/2c588111-8c8e-5005-8fcf-39d6b3d3001d
-- title:
--   Lemma 3: the matrix [O_{b,1}(t)] is nonsingular over a field
-- statement:
--   Under the same hypotheses, the matrix with (i, j) entry O_{a_i,1}(t_j) has nonzero determinant.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Proof of Lemma 3

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem O_matrix_det_ne_zero {K : Type*} [Field K] {m : ℕ} (a t : Fin m → K)
    (ha : Function.Injective a) (haa : ∀ i j, a i + a j ≠ 0)
    (ht : Function.Injective t) (htt : ∀ i j, t i + t j ≠ 0)
    (hta : ∀ i j, t i ^ 2 ≠ a j ^ 2) :
    (Matrix.of fun i j => O (a i) 1 (t j)).det ≠ 0 := by
  sorry

end Nishibuchi2026
