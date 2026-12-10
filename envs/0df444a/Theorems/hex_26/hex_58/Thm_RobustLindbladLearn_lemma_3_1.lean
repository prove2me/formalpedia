-- Prove2me | Theorems.hex_26.hex_58.Thm_RobustLindbladLearn_lemma_3_1
-- name    : RobustLindbladLearn.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:59.884591+00:00
-- url     : https://prove2.me/theorems/26589b2b-fc25-51be-8997-a0a7ef8b8bb0
-- title:
--   Lemma 3.1 — global inversion formula χ_{P,Q} = 2^{−3n} Σ_{P′,Q′} L_{P′,Q′} Tr(P′QQ′P)
-- statement:
--   Lemma 3.1 (Global inversion formula), arXiv:2606.23652v2, p. 12. For every linear map L on M_{2^n} with χ-coefficients (8) and PTM (7), and all Pauli strings P, Q, χ_{P,Q} = 2^{−3n} Σ_{P',Q' ∈ P_n} L_{P',Q'} Tr(P' Q Q' P).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - generalization: L the PTM of the generator (8), (12) → every linear map L on M_{2^n} with its χ-coefficients (8) and PTM (7); reason: the derivation uses only (8) and (12); specializes to generators
--   - encoding: χ-coefficients of the expansion (8) → chi L P Q, the coordinate of L along the orthonormal basis P•Q for the normalized Frobenius inner product; reason: the P•Q are orthonormal, so the coordinates of the unique expansion are these inner products
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.1, p. 12

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.1 (Global inversion formula), arXiv:2606.23652v2, p. 12. For every linear map `L` on
`M_{2^n}` with χ-coefficients (8) and PTM (7), and all Pauli strings `P, Q`,
`χ_{P,Q} = 2^{−3n} Σ_{P',Q' ∈ P_n} L_{P',Q'} Tr(P' Q Q' P)`. -/
theorem lemma_3_1 (n : ℕ) (L : SOp n) (P Q : Pauli n) :
    chi L P Q = ((2 : ℂ) ^ (3 * n))⁻¹ *
      ∑ P' : Pauli n, ∑ Q' : Pauli n, ptm L P' Q' * (pm P' * pm Q * pm Q' * pm P).trace := by sorry

end RobustLindbladLearn
