-- Prove2me | Theorems.hex_13.hex_36.Thm_QROMSuccinctQMA_claim_5_12
-- name    : QROMSuccinctQMA.claim_5_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:08.681331+00:00
-- url     : https://prove2.me/theorems/13360656-0f62-591c-afe2-8886d120249b
-- title:
--   Claim 5.12: ‖Π_t(I − |0̂⟩⟨0̂|)_{D[x]} Π_NoCol |0̂⟩⟨0̂|_{D[x]} Π_t‖ ≤ 2^{−(m−1)/2}√t
-- statement:
--   For every x ∈ X and every query bound t, ‖Π_t (I − |0̂^m⟩⟨0̂^m|)_{D[x]} Π_NoCol |0̂^m⟩⟨0̂^m|_{D[x]} Π_t‖ ≤ 2^{−(m−1)/2} √t.
--
--   Differences from the source:
--   - generalization: the section's domain X = {0,1}^n → any finite domain X; reason: the claim and its proof use no structure of X; X = {0,1}^n is a special case
-- source:
--   Chiesa and Hu, Succinct Arguments for QMA in the Quantum Random Oracle Model, arXiv:2609.37429v2, Claim 5.12 (proof of Claim 5.7), p. 35

import Mathlib
import Definitions.hex_38.hex_b5.Def_QROMSuccinctQMA_CompressedOracle

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

namespace QROMSuccinctQMA

/-- **Claim 5.12** (arXiv:2609.37429v2, Claim 5.12 in the proof of Claim 5.7, p. 35). For every
`x ∈ X` and every query bound `t`,
`‖Π_t (I − |0̂^m⟩⟨0̂^m|)_{D[x]} Π_NoCol |0̂^m⟩⟨0̂^m|_{D[x]} Π_t‖ ≤ 2^{−(m−1)/2} √t`. -/
theorem claim_5_12 {X : Type} [Fintype X] [DecidableEq X] (m t : ℕ) (x : X) :
    opNorm (PiSize X m t * siteOp x (1 - hatZeroProj m) * PiNoCol X m * siteOp x (hatZeroProj m) *
      PiSize X m t) ≤ (2 : ℝ) ^ (-((m : ℝ) - 1) / 2) * Real.sqrt t := by sorry

end QROMSuccinctQMA
