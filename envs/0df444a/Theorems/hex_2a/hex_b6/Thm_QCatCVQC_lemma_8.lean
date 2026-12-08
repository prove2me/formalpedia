-- Prove2me | Theorems.hex_2a.hex_b6.Thm_QCatCVQC_lemma_8
-- name    : QCatCVQC.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:47.955937+00:00
-- url     : https://prove2.me/theorems/2ab6c324-a8df-5d60-ac29-45a8cb90c278
-- title:
--   Lemma 8 — real Y-free gates are symmetric
-- statement:
--   Every real Y-free gate $U$ on $r$ qubits (real entries; Pauli coefficient $2^{-r}\mathrm{Tr}(PU)=0$ for every Pauli string containing $Y$) is symmetric: $U^{\mathsf T}=U$.
--
--   Differences from the source:
--   - generalization: a real Y-free gate → every real Y-free r-qubit matrix (unitarity not assumed); reason: the argument uses only the Pauli expansion
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 72 (PDF 75), Lemma 8

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Lemma 8 (Real Y-free implies symmetric)** (arXiv:2602.09282v2, p. 72, PDF 75). Every real
Y-free gate is symmetric. -/
theorem lemma_8 (r : ℕ) (U : Matrix (Bits r) (Bits r) ℂ) (hreal : IsRealMat U) (hY : YFree U) :
    Uᵀ = U := by sorry

end QCatCVQC
