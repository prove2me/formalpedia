-- Prove2me | Theorems.hex_03.hex_6e.Thm_QROMSuccinctQMA_claim_5_11
-- name    : QROMSuccinctQMA.claim_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:27.901763+00:00
-- url     : https://prove2.me/theorems/036edfe3-a263-5fcd-b9d8-ff65a8c11368
-- title:
--   Claim 5.11: ‖Π_t[Π_NoHatZero, A]Π_t‖ ≤ 2√t max_x ‖Π_t(I − |0̂⟩⟨0̂|)_{D[x]} A |0̂⟩⟨0̂|_{D[x]} Π_t‖ for self-adjoint A commuting with every |⊥⟩⟨⊥|_{D[x]}
-- statement:
--   For an operator A on the database D (domain X, output length m) and any other registers R, if A = A† and A commutes with |⊥⟩⟨⊥|_{D[x]} for every x ∈ X, then for every t:
--   ‖Π_t [Π_NoHatZero, A] Π_t‖ ≤ 2√t · max_{x∈X} ‖Π_t (I − |0̂^m⟩⟨0̂^m|)_{D[x]} A |0̂^m⟩⟨0̂^m|_{D[x]} Π_t‖.
--
--   Differences from the source:
--   - generalization: the section's domain X = {0,1}^n → any finite domain X; reason: the claim and its proof use no structure of X; X = {0,1}^n is a special case
--   - encoding: max_{x∈X} → ⨆ over x ∈ X (a maximum over a finite set; 0 if X is empty, where the left side is 0); reason: Lean convention; same value for nonempty X
-- source:
--   Chiesa and Hu, Succinct Arguments for QMA in the Quantum Random Oracle Model, arXiv:2609.37429v2, Claim 5.11 (proof of Claim 5.7), p. 34

import Mathlib
import Definitions.hex_38.hex_b5.Def_QROMSuccinctQMA_CompressedOracle

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

namespace QROMSuccinctQMA

/-- **Claim 5.11** (arXiv:2609.37429v2, Claim 5.11 in the proof of Claim 5.7, p. 34). For an
operator `A` on the database `D` and other registers `R`, if `A = A†` and `A` commutes with
`|⊥⟩⟨⊥|_{D[x]}` for every `x ∈ X`, then
`‖Π_t [Π_NoHatZero, A] Π_t‖ ≤ 2√t · max_{x∈X} ‖Π_t (I − |0̂^m⟩⟨0̂^m|)_{D[x]} A |0̂^m⟩⟨0̂^m|_{D[x]} Π_t‖`. -/
theorem claim_5_11 {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] (m t : ℕ)
    (A : Matrix (R × DB X m) (R × DB X m) ℂ) (hA : Aᴴ = A)
    (hbot : ∀ x : X, comm A (onSnd (siteOp x (botProj m))) = 0) :
    opNorm (onSnd (PiSize X m t) * comm (onSnd (PiNoHatZero X m)) A * onSnd (PiSize X m t)) ≤
      2 * Real.sqrt t * ⨆ x : X, opNorm (onSnd (PiSize X m t) * onSnd (siteOp x (1 - hatZeroProj m)) * A *
        onSnd (siteOp x (hatZeroProj m)) * onSnd (PiSize X m t)) := by sorry

end QROMSuccinctQMA
