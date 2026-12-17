-- Prove2me | Theorems.hex_41.hex_2a.Thm_Nishibuchi2026_E_matrix_det_ne_zero
-- name    : Nishibuchi2026.E_matrix_det_ne_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:40:00.368701+00:00
-- url     : https://prove2.me/theorems/412a3456-c722-5f69-b25b-08a7703df3e0
-- title:
--   Lemma 3: the matrix [E_{a,1}(t)] is nonsingular over a field
-- statement:
--   Over a field, for m distinct values a_i with a_i + a_j ≠ 0, and m distinct t_j with t_i + t_j ≠ 0 and t_i^2 ≠ a_j^2, the matrix with (i, j) entry E_{a_i,1}(t_j) has nonzero determinant.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Proof of Lemma 3

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem E_matrix_det_ne_zero {K : Type*} [Field K] {m : ℕ} (a t : Fin m → K)
    (ha : Function.Injective a) (haa : ∀ i j, a i + a j ≠ 0)
    (ht : Function.Injective t) (htt : ∀ i j, t i + t j ≠ 0)
    (hta : ∀ i j, t i ^ 2 ≠ a j ^ 2) :
    (Matrix.of fun i j => E (a i) 1 (t j)).det ≠ 0 := by
  sorry

end Nishibuchi2026
