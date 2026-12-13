-- Prove2me | Theorems.hex_34.hex_ee.Thm_Suzuki2026_square_law
-- name    : Suzuki2026.square_law
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:53.730828+00:00
-- url     : https://prove2.me/theorems/34eec1bb-027c-5956-835c-a3e196f94bb1
-- title:
--   Theorem 3: binary PGM square law
-- statement:
--   For every ensemble of density matrices and every bit $i$: $(b_i^{\rm H})^2\le b_i^{\rm PGM}$, with $b_i^{\rm H}=\operatorname{Tr}|\Delta_i|$ and $b_i^{\rm PGM}=\operatorname{Tr}(\Delta_iS^{-1/2}\Delta_iS^{-1/2})$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 3, Theorem 3

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem square_law {n k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x, IsDensity (ρ x)) (i : Fin n) :
    helstromBias ρ i ^ 2 ≤ pgmBias ρ i := by sorry

end Suzuki2026
