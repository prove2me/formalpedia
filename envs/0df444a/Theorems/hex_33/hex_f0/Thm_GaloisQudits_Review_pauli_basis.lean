-- Prove2me | Theorems.hex_33.hex_f0.Thm_GaloisQudits_Review_pauli_basis
-- name    : GaloisQudits.Review.pauli_basis
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:36.333638+00:00
-- url     : https://prove2.me/theorems/33f09085-b9e4-55e0-aaf4-a8225170aa12
-- title:
--   Sec. 3.2.2, footnote 11 — the Paulis form an orthonormal basis of matrices
-- statement:
--   On $n$ Galois qudits, the $q^{2n}$ Paulis $X^aZ^b$ ($a,b\in\mathbb F_q^n$) are orthonormal for the normalised Hilbert-Schmidt inner product:
--   $$\frac1{q^n}\operatorname{Tr}\big((X^aZ^b)^\dagger X^cZ^d\big)=\delta_{a,c}\,\delta_{b,d}.$$
--   Every complex $q^n\times q^n$ matrix $U$ has a unique expansion $U=\sum_{a,b}c_{a,b}X^aZ^b$, namely with $c_{a,b}=q^{-n}\operatorname{Tr}((X^aZ^b)^\dagger U)$.
--
--   This expansion is the one through which $\Pi_{\mathbf B}$ is defined in Eq. (64).
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
--   - generalization: footnote 11 (q × q matrices) displayed for one qudit → stated for n qudits (a finite set of sites); reason: p. 14 asserts all properties carry over to n qudits; n = 1 recovers the displayed statement
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 3.2.2, footnote 11, p. 13

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 3.2.2, footnote 11 (arXiv:2605.18981v1, p. 13): the Paulis `X^a Z^b` are orthonormal for
`⟨A, B⟩ = q^{-n} Tr(A†B)`, and every complex matrix has a unique expansion in them, with the
coefficients `pauliCoeff U a b` (stated for any finite set of qudits; one qudit is `ι = Fin 1`). -/
theorem pauli_basis {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ a b c d : ι → F,
      (Fintype.card (ι → F) : ℂ)⁻¹ * Matrix.trace (star (pauliX a * pauliZ b) * (pauliX c * pauliZ d)) =
        if a = c ∧ b = d then 1 else 0) ∧
    (∀ (U : Matrix (ι → F) (ι → F) ℂ) (c : (ι → F) → (ι → F) → ℂ),
      U = ∑ a, ∑ b, c a b • (pauliX a * pauliZ b) ↔ c = fun a b => pauliCoeff U a b) := by sorry

end GaloisQudits.Review
