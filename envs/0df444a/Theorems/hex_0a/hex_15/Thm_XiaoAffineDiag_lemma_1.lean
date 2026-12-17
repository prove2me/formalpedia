-- Prove2me | Theorems.hex_0a.hex_15.Thm_XiaoAffineDiag_lemma_1
-- name    : XiaoAffineDiag.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:41.412768+00:00
-- url     : https://prove2.me/theorems/0a15d41d-0654-5ce0-a07a-3a4c925b2c82
-- title:
--   Lemma 1 — Pauli error propagation: $UPU^\dagger\in\mathcal{XD}^{(\ell-1)}_n$ for $U\in\mathcal{AD}^{(\ell)}_n$, $\ell\ge2$
-- statement:
--   Let $\ell\ge2$, $U\in\mathcal{AD}^{(\ell)}_n$ and $P\in\mathcal P_n$. Then $UPU^\dagger\in\mathcal{XD}^{(\ell-1)}_n=\{D\,X(a):D\in\mathcal D^{(\ell-1)}_n,\ a\in\mathbb Z_2^n\}$, which the paper writes $\mathcal D^{(\ell-1)}_n\rtimes\langle X\rangle_n$.
--
--   Differences from the source:
--   - encoding: $U^\dagger$; $\mathcal{XD}^{(\ell-1)}_n\equiv\mathcal D^{(\ell-1)}_n\rtimes\langle X\rangle_n$ → the inverse in the unitary group; the set $\{D\,X(a)\}$; reason: equal to the adjoint for unitaries; the semidirect product is that set of products
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Lemma 1, p. 2, Eq. (2)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup

open Matrix

namespace XiaoAffineDiag

/-- **Lemma 1** (Pauli error propagation; arXiv:2610.03605v1, p. 2, Eq. (2)). Let `ℓ ≥ 2`,
`U ∈ AD(ℓ)_n` and `P ∈ P_n`. Then `U P U† ∈ XD(ℓ−1)_n = {D X(a) : D ∈ D(ℓ−1)_n, a ∈ ℤ₂ⁿ}`. -/
theorem lemma_1 (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) (U : UG n) (hU : U ∈ adGroup n ℓ) (P : UG n)
    (hP : P ∈ pauliGroup n) :
    U * P * U⁻¹ ∈ xdLevel n (ℓ - 1) := by sorry

end XiaoAffineDiag
