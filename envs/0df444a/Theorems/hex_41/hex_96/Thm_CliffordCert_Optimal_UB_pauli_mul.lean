-- Prove2me | Theorems.hex_41.hex_96.Thm_CliffordCert_Optimal_UB_pauli_mul
-- name    : CliffordCert.Optimal.UB.pauli_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:39.596669+00:00
-- url     : https://prove2.me/theorems/4196de88-5af6-5b7f-964f-4d299ecacba4
-- title:
--   Products of Pauli matrices
-- statement:
--   For binary labels $v=(a,b)$ and $w=(a',b')$ in $\mathbb F_2^n\oplus\mathbb F_2^n$, let $P_v=\bigotimes_j i^{a_jb_j}X^{a_j}Z^{b_j}$ be the Hermitian Pauli matrices of Eq. (18). Then $P_0=I$, and
--   $$P_vP_w=c\,P_{v+w}\qquad\text{for some }c\in\{1,-1,i,-i\}.$$
--
--   Thus Pauli matrices multiply like their labels up to a fourth root of unity; this is the group law underlying the symplectic description of the Pauli group.
-- source:
--   Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, §B.2, Eq. (18)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem UB.pauli_mul {n : ℕ} (v w : Label n) :
    pauli (0 : Label n) = 1 ∧
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauli v * pauli w = c • pauli (v + w) := by sorry
end CliffordCert.Optimal
