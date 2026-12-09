-- Prove2me | Theorems.hex_2f.hex_41.Thm_HKOT23_FiniteSampler_two_level_special_unitary_generation
-- name    : HKOT23.FiniteSampler.two_level_special_unitary_generation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:21:59.294409+00:00
-- url     : https://prove2.me/theorems/2f41346e-272b-5f12-af7a-b0e7b4c39abf
-- title:
--   Two-coordinate rotations generate the special unitary group
-- statement:
--   A subgroup containing each two-coordinate special unitary rotation is the full special unitary group.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_94.hex_72.Thm_HKOT23_FiniteSampler_givens_first_column
import Theorems.hex_a6.hex_7c.Thm_HKOT23_FiniteSampler_fixed_column_compression
import Theorems.hex_0e.hex_30.Thm_HKOT23_FiniteSampler_reassociate_two_level_blocks
open Matrix HKOT23.FiniteSampler

open Classical in
theorem HKOT23.FiniteSampler.two_level_special_unitary_generation (n : ℕ) (H : Subgroup (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ))
    (hH : ∀ (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) (W : Matrix.specialUnitaryGroup (Fin 2) ℂ) (U : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ),
      U.val = Matrix.reindex e e (Matrix.fromBlocks W.val 0 0 1) → U ∈ H) : H = ⊤ := by sorry
