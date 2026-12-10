-- Prove2me | Theorems.hex_01.hex_f9.Thm_EisertEntQIT_SchmidtMeasure_lemma_2_18
-- name    : EisertEntQIT.SchmidtMeasure.lemma_2_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:34.14726+00:00
-- url     : https://prove2.me/theorems/01f9d14a-5659-51dd-99aa-496acdc4ce31
-- title:
--   Lemma 2.18 — the Schmidt measure of every $N$-party GHZ state is $1$
-- statement:
--   Let $N\ge2$ and $d_1,\dots,d_N\ge2$. On $\mathbb C^{d_1}\otimes\cdots\otimes\mathbb C^{d_N}$ let $|\psi\rangle=(|0^{\otimes N}\rangle+|1^{\otimes N}\rangle)/\sqrt2$ be the $N$-party GHZ vector. Then the Schmidt measure (the convex roof of $\log_2$ of the minimal number of product terms) satisfies $E_S(|\psi\rangle\langle\psi|)=1$.
--
--   Differences from the source:
--   - reading: N-party GHZ states → N ≥ 2; reason: §2.3 treats multi-partite systems split into k = 2, …, N parts (pp. 43-44); for N = 1 the vector (|0⟩+|1⟩)/√2 is a product vector and E_S = 0
--   - generalization: GHZ vectors (|0^{⊗N}⟩+|1^{⊗N}⟩)/√2 in H = ℂ^{d_1} ⊗ … ⊗ ℂ^{d_N}, the qubit case (ℂ²)^{⊗N} in the examples → any local dimensions d_k ≥ 2, with |0⟩, |1⟩ the first two basis vectors; reason: d_k = 2 is the qubit case; d_k ≥ 2 is needed for |1⟩ to exist
--   - encoding: E_S(|ψ⟩⟨ψ|) = log₂ r (Eq. (2.130)) → the convex roof schmidtMeasure applied to |ψ⟩⟨ψ|; reason: a pure state decomposes only into multiples of ψ, so the convex roof of a pure state is log₂ r
--   - reading: E_S(σ) = min Σ_i λ_i E_S(|ψ_i⟩⟨ψ_i|) over decompositions (2.132) (Eq. (2.131)) → E_S(σ) = sInf of the same value set over finite pure-state decompositions; reason: the book writes min; the definition takes the infimum without asserting attainment, which equals the minimum whenever it exists
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.18, p. 47

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-- **Lemma 2.18** (p. 47, Eqs. (2.140)-(2.141)). The Schmidt measure is normalized: for every
number `N ≥ 2` of parties and local dimensions `d_k ≥ 2`, the `N`-party GHZ state
`|ψ⟩ = (|0^{⊗N}⟩ + |1^{⊗N}⟩)/√2` has `E_S(|ψ⟩⟨ψ|) = 1`. -/
theorem lemma_2_18 {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) :
    schmidtMeasure (proj (ghz d)) = 1 := by sorry

end EisertEntQIT.SchmidtMeasure
