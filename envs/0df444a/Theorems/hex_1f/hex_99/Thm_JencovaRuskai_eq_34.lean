-- Prove2me | Theorems.hex_1f.hex_99.Thm_JencovaRuskai_eq_34
-- name    : JencovaRuskai.eq_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:00.069484+00:00
-- url     : https://prove2.me/theorems/1f9996d4-76cb-5ff5-8b80-672977fc2632
-- title:
--   Eqs. (34)-(35): the $J_p$ generalization of strong subadditivity, and SSA at $p=1$
-- statement:
--   Let $A_{123}$ be positive definite on $\mathcal H_1\otimes\mathcal H_2\otimes\mathcal H_3$, $A_{12}=\operatorname{Tr}_3A_{123}$, $A_{23}=\operatorname{Tr}_1A_{123}$, $A_2=\operatorname{Tr}_1A_{12}$. Then for every $p\in(0,2]$
--   $$J_p(I_{23},A_{23},A_2\otimes I_3)\le J_p(I_{123},A_{123},A_{12}\otimes I_3),\qquad(34)$$
--   and (the case $p=1$) strong subadditivity $S(A_2)+S(A_{123})\le S(A_{12})+S(A_{23})$ (35), $S(A)=-\operatorname{Tr}A\log A$.
--
--   Differences from the source:
--   - reading: (34) obtained by "applying (28)" with no range of p → every p ∈ (0, 2]; reason: (28) holds for p ∈ (0, 2] (Theorem 7)
--   - reading: the derivation line "H(A_23, A_2 ⊗ I_2)" → not part of the claim; A_2 ⊗ I_3 is meant; reason: index slip in the intermediate computation; the stated (34)-(35) are unaffected
--   - encoding: S(A) = −Tr A log A → the published FuchsThesis.Holevo.vnEntropy, −Σ λ_j ln λ_j over eigenvalues; reason: equal for positive semidefinite matrices; natural logarithm, no normalization, as in the paper
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Eqs. (34)-(35) (SSA generalization), p. 11

import Mathlib
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Eqs. (34)-(35), p. 11 (PDF 36). Let `A_123` be positive definite on
`H_1 ⊗ H_2 ⊗ H_3` (indexed by `m × (n × k)`), `A_12 = Tr_3 A_123`, `A_23 = Tr_1 A_123`,
`A_2 = Tr_1 A_12`. Then
(34) `J_p(I_23, A_23, A_2 ⊗ I_3) ≤ J_p(I_123, A_123, A_12 ⊗ I_3)` for every `p ∈ (0, 2]`, and
(35) strong subadditivity `S(A_2) + S(A_123) ≤ S(A_12) + S(A_23)`, `S(A) = −Tr A log A`. -/
theorem eq_34 {m n k : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype k] [DecidableEq k] [Nonempty k] (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) (hA : A.PosDef) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      Jp p 1 (WildeQIT.partialTraceLeft A) (WildeQIT.partialTraceLeft (ptr3 A) ⊗ₖ (1 : Matrix k k ℂ)) ≤ Jp p 1 A (tensorId3 (ptr3 A))) ∧
    FuchsThesis.Holevo.vnEntropy (WildeQIT.partialTraceLeft (ptr3 A)) + FuchsThesis.Holevo.vnEntropy A ≤ FuchsThesis.Holevo.vnEntropy (ptr3 A) + FuchsThesis.Holevo.vnEntropy (WildeQIT.partialTraceLeft A) := by sorry

end JencovaRuskai
