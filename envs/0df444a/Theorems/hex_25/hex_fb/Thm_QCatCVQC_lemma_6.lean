-- Prove2me | Theorems.hex_25.hex_fb.Thm_QCatCVQC_lemma_6
-- name    : QCatCVQC.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:46.945614+00:00
-- url     : https://prove2.me/theorems/25fb5999-9f93-5f65-b659-d46359ecaa6d
-- title:
--   Lemma 6 — $C_H\cdot C_Z$ simulates the $T$ gate
-- statement:
--   Write $T=A_T+iB_T$ with $A_T=\mathrm{diag}(1,\tfrac1{\sqrt2})$, $B_T=\mathrm{diag}(0,\tfrac1{\sqrt2})$. Then (a) $A_T\otimes I_2+B_T\otimes J$ is a real orthogonal matrix; (b) $C_H\cdot C_Z=A_T\otimes I_2+B_T\otimes J$; (c) $C_H$ and $C_Z$ are Y-free with
--
--   $$C_H=\tfrac12(I\otimes I+Z\otimes I)+\tfrac1{2\sqrt2}(I\otimes X+I\otimes Z-Z\otimes X-Z\otimes Z),\qquad C_Z=\tfrac12(I\otimes I+Z\otimes I+I\otimes Z-Z\otimes Z).$$
--
--   Tensor order: work qubit, then encoding ancilla.
--
--   Differences from the source:
--   - reading: 'Write T = A_T + iB_T' → asserted as the first conjunct; reason: the decomposition is a claim about the given matrices
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 71 (PDF 74), Lemma 6

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Lemma 6 (`C_H · C_Z` simulates the `T` gate)** (arXiv:2602.09282v2, p. 71, PDF 74). Write
`T = A_T + i B_T`, `A_T = diag(1, 1/√2)`, `B_T = diag(0, 1/√2)`. Then (a) `A_T ⊗ I₂ + B_T ⊗ J` is a real
orthogonal matrix; (b) `C_H · C_Z = A_T ⊗ I₂ + B_T ⊗ J`; (c) `C_H` and `C_Z` are Y-free, with Pauli
decompositions `C_H = ½(I⊗I + Z⊗I) + (1/(2√2))(I⊗X + I⊗Z − Z⊗X − Z⊗Z)` and
`C_Z = ½(I⊗I + Z⊗I + I⊗Z − Z⊗Z)`. (Tensor order: work qubit ⊗ `anc`.) -/
theorem lemma_6 :
    matT = matAT + Complex.I • matBT ∧
    (IsRealMat (kr2 matAT 1 + kr2 matBT matJ) ∧
      (kr2 matAT 1 + kr2 matBT matJ)ᵀ * (kr2 matAT 1 + kr2 matBT matJ) = 1) ∧
    CH2 * CZ2 = kr2 matAT 1 + kr2 matBT matJ ∧
    (YFree CH2 ∧ YFree CZ2 ∧
      CH2 = (1 / 2 : ℂ) • (kr2 1 1 + kr2 matZ 1) +
        (1 / (2 * Real.sqrt 2) : ℂ) • (kr2 1 matX + kr2 1 matZ - kr2 matZ matX - kr2 matZ matZ) ∧
      CZ2 = (1 / 2 : ℂ) • (kr2 1 1 + kr2 matZ 1 + kr2 1 matZ - kr2 matZ matZ)) := by sorry

end QCatCVQC
