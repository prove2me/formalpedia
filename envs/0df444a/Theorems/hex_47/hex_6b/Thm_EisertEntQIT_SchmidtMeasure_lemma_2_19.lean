-- Prove2me | Theorems.hex_47.hex_6b.Thm_EisertEntQIT_SchmidtMeasure_lemma_2_19
-- name    : EisertEntQIT.SchmidtMeasure.lemma_2_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:37.177663+00:00
-- url     : https://prove2.me/theorems/476bc3c0-df0d-51d5-9880-1b19750514e5
-- title:
--   Lemma 2.19 (corrected: subadditive for all $N$, additive for $N\le2$) — $E_S(\psi_1^{\otimes n}\otimes\psi_2^{\otimes m})\le nE_S(\psi_1)+mE_S(\psi_2)$
-- statement:
--   Let the parties $A_1,\dots,A_N$ share $n$ $N$-partite systems in the pure state $|\psi_1\rangle\langle\psi_1|$ and $m$ $N$-partite systems in the pure state $|\psi_2\rangle\langle\psi_2|$ ($\psi_1,\psi_2$ unit vectors), party $A_k$ holding the $k$-th factor of every system. Then
--   $$E_S(|\psi_1\rangle\langle\psi_1|^{\otimes n}\otimes|\psi_2\rangle\langle\psi_2|^{\otimes m})\le nE_S(|\psi_1\rangle\langle\psi_1|)+mE_S(|\psi_2\rangle\langle\psi_2|),$$
--   and if $N\le2$ equality holds.
--
--   Differences from the source:
--   - correction: E_S(|ψ₁⟩⟨ψ₁|^{⊗n} ⊗ |ψ₂⟩⟨ψ₂|^{⊗m}) = n E_S(|ψ₁⟩⟨ψ₁|) + m E_S(|ψ₂⟩⟨ψ₂|) for every N (Eq. (2.142)) → ≤ for every N, and = when N ≤ 2; reason: false as printed for N = 3: E_S(W) = log₂ 3 (Example 2.22, p. 48), but the tensor rank of W ⊗ W (each party holding two qubits) is 7 < 9 (Yu, Chitambar, Guo, Duan, Phys. Rev. A 81, 014301 (2010)), so E_S(W^{⊗2}) = log₂ 7 < 2 log₂ 3. The inequality holds since the product of minimal decompositions is a decomposition; for N = 2 the minimal number of product terms is the Schmidt rank, which is multiplicative; for N ≤ 1 both sides are 0
--   - generalization: ψ₁, ψ₂ states on the same H → states on possibly different N-partite systems (local bases ι k and ι′ k); reason: taking ι′ = ι gives the book's statement
--   - generalization: n and m numbers of shared systems → all n, m ∈ ℕ, including 0 (zero copies is the trivial one-dimensional system); reason: n, m ≥ 1 are instances; at n = 0 or m = 0 the corresponding term drops on both sides
--   - encoding: states of quantum systems held by the same parties → the grouped tensor product: party k holds the k-th factor of every system (local basis ι k × ι′ k, resp. Fin n → ι k); reason: this is the book's meaning of "held by the same parties" (p. 47); the result is again an N-partite system
--   - reading: E_S(σ) = min Σ_i λ_i E_S(|ψ_i⟩⟨ψ_i|) over decompositions (2.132) (Eq. (2.131)) → E_S(σ) = sInf of the same value set over finite pure-state decompositions; reason: the book writes min; the definition takes the infimum without asserting attainment, which equals the minimum whenever it exists
--   - generalization: the N-partite system of §2.3 with N ≥ 2 parties (multi-partite; k-splits with k = 2, …, N, pp. 43-44) → every N ∈ ℕ, including N = 0 and N = 1; reason: the N ≥ 2 instances are the book's statement; for N ≤ 1 every vector is a product vector, so every Schmidt measure involved is 0
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.19, p. 47

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-- **Lemma 2.19** (p. 47, Eq. (2.142)), corrected. The parties `A_1, …, A_N` share `n`
`N`-partite systems in the pure state `|ψ₁⟩⟨ψ₁|` and `m` `N`-partite systems in the pure state
`|ψ₂⟩⟨ψ₂|` (party `A_k` holds the `k`-th factor of every system). Then
`E_S(|ψ₁⟩⟨ψ₁|^{⊗n} ⊗ |ψ₂⟩⟨ψ₂|^{⊗m}) ≤ n E_S(|ψ₁⟩⟨ψ₁|) + m E_S(|ψ₂⟩⟨ψ₂|)` for every `N`, with
equality when `N ≤ 2`. (Equality as printed fails for `N = 3`: the tensor rank of `W ⊗ W` is
`7 < 9`.) -/
theorem lemma_2_19 {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ₁ : Vec ι) (ψ₂ : Vec ι') (h₁ : IsUnitVec ψ₁) (h₂ : IsUnitVec ψ₂) (n m : ℕ) :
    schmidtMeasure (groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)) ≤
        n * schmidtMeasure (proj ψ₁) + m * schmidtMeasure (proj ψ₂) ∧
      (N ≤ 2 →
        schmidtMeasure (groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)) =
          n * schmidtMeasure (proj ψ₁) + m * schmidtMeasure (proj ψ₂)) := by sorry

end EisertEntQIT.SchmidtMeasure
