-- Prove2me | Theorems.hex_15.hex_cf.Thm_EisertEntQIT_Negativity_lemma_C_2
-- name    : EisertEntQIT.Negativity.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:41.623487+00:00
-- url     : https://prove2.me/theorems/15cf4bb9-4e1d-5d42-9d85-4252603fb82d
-- title:
--   Lemma C.2 — $\|ABA^\dagger\|\le\|A^\dagger A|B|\|$ in trace norm for Hermitian $B$
-- statement:
--   Let $A,B$ be complex $n\times n$ matrices with $B=B^\dagger$. Then
--   $$\|ABA^\dagger\|\le\|A^\dagger A\,|B|\,\|,$$
--   where $\|\cdot\|$ is the trace norm and $|B|=(B^2)^{1/2}$.
--
--   Differences from the source:
--   - encoding: $|B|=(B^2)^{1/2}$ → `matAbs B` $=(B^\dagger B)^{1/2}$; reason: the same matrix for Hermitian $B$, and the trace norm of the chapter is defined with the same modulus.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma C.2, p. VIII

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

set_option autoImplicit false

namespace EisertEntQIT.Negativity

open Matrix

/-- **Lemma C.2** (Eisert, arXiv:quant-ph/0610253v1, p. VIII, Eq. (7.25)). For `n × n` complex
matrices `A`, `B` with `B = B†`, `‖A B A†‖ ≤ ‖A†A |B|‖` in the trace norm, where
`|B| = (B†B)^{1/2} = (B²)^{1/2}`. -/
theorem lemma_C_2 (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    traceNorm (A * B * Aᴴ) ≤ traceNorm (Aᴴ * A * matAbs B) := by sorry

end EisertEntQIT.Negativity
