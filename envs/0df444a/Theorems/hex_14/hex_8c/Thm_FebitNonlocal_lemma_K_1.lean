-- Prove2me | Theorems.hex_14.hex_8c.Thm_FebitNonlocal_lemma_K_1
-- name    : FebitNonlocal.lemma_K_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:34.32195+00:00
-- url     : https://prove2.me/theorems/148cec81-4d81-5483-a327-5e046caaeea1
-- title:
--   Lemma K.1 (corrected: $n\ge3$ and full Schmidt rank) — a ring identity $(\bigotimes_{\rm odd}U_i)|\zeta\rangle=(\bigotimes_{\rm even}U_i)|\zeta\rangle$ forces every $U_i$ to be a product of unitaries
-- statement:
--   Let $n\ge3$ and let $|\zeta_1\rangle_{J_1J'_1},\dots,|\zeta_n\rangle_{J_nJ'_n}$ be bipartite unit vectors of full Schmidt rank (both reduced states have dense range, i.e. trivial kernel). Let $U_i$, $1\le i\le n$, be unitary operators on $H_{J'_i}\otimes H_{J_{i+1}}$ (indices modulo $n$) such that
--   $$\Big(\bigotimes_{i\ \rm odd}U_i\Big)|\zeta_1\rangle\otimes\cdots\otimes|\zeta_n\rangle=\Big(\bigotimes_{i\ \rm even}U_i\Big)|\zeta_1\rangle\otimes\cdots\otimes|\zeta_n\rangle$$
--   (the factors regrouped into the pairs $(J'_i,J_{i+1})$). Then each $U_i$ is of product form: $U_i=A_i\otimes B_i$ with unitaries $A_i$ on $H_{J'_i}$ and $B_i$ on $H_{J_{i+1}}$.
--
--   Differences from the source:
--   - correction: any n ≥ 1 and any bipartite states |ζ_i⟩ → n ≥ 3 and every ζ_i of full Schmidt rank (leftSupport ζ_i = ⊤ and rightSupport ζ_i = ⊤); reason: the printed lemma is false: (a) n = 1, U_1 = SWAP fixes ζ_1 = Φ⁺ and is not a product; (b) n = 2, ζ_1 = ζ_2 = Φ⁺, U_1 = CNOT on (J′_1, J_2) and U_2 = CNOTᵀ written on (J′_2, J_1) satisfy the hypothesis ((M ⊗ 1)Φ⁺ = (1 ⊗ Mᵀ)Φ⁺); (c) product states ζ_i = |00⟩ with U_1 = CNOT (controlled on J′_1), U_2 = U_3 = 1, n = 3; all checked numerically (numerics/k1.py). Full Schmidt rank is the proof's own "without loss of generality λ_i > 0" (p. 63) and holds in the application, where the J spaces are supports (F.22); Lemma F.7 is used only for N ≥ 3, while Theorem F.9 (N = 2) assumes the factorization (F.44) instead. Excluded: n ≤ 2 and states with a reduced state of nontrivial kernel
--   - reading: "bipartite quantum states" → unit vectors ζ_i ∈ ℓ²(J_i × J′_i); reason: pure states
--   - reading: "U_i is of product form, i.e., product of unitaries acting on H_{J′_i} and H_{J_{i+1}}" → U_i v = (A_i ⊗ B_i) v for every v, with A_i, B_i unitaries (linear isometric equivalences); reason: operator equality on the whole space
--   - encoding: odd/even paper indices 1, …, n → 0-based index k = i − 1: "i odd" ⇔ k even; reason: relabelling
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
-- source:
--   arXiv:2606.12363v1, Lemma K.1, p. 65

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic

universe u

namespace FebitNonlocal

/-- **Lemma K.1** (arXiv:2606.12363v1, p. 65; corrected: `n ≥ 3` and full Schmidt rank). Let
`n ≥ 3`, let `ζᵢ ∈ H_{Jᵢ} ⊗̂ H_{J'ᵢ}` (`i = 1, …, n` = indices `0, …, n-1`) be bipartite unit
states of full Schmidt rank (both reduced states have dense range), and let `Uᵢ` be unitaries on
`H_{J'ᵢ} ⊗̂ H_{J_{i+1}}` (indices mod `n`) with
`(⊗_{i odd} Uᵢ)|ζ₁⟩ ⊗ ⋯ ⊗ |ζ_n⟩ = (⊗_{i even} Uᵢ)|ζ₁⟩ ⊗ ⋯ ⊗ |ζ_n⟩`
(the factors regrouped into the pairs `(J'ᵢ, J_{i+1})`; paper index `i` odd ⇔ index `i - 1` even).
Then each `Uᵢ` is of product form `Aᵢ ⊗ Bᵢ` with unitaries `Aᵢ` on `H_{J'ᵢ}`, `Bᵢ` on `H_{J_{i+1}}`. -/
theorem lemma_K_1 (n : ℕ) (hn : 3 ≤ n) (J J' : Fin n → Type u)
    (ζ : ∀ i, L2 (J i × J' i)) (hunit : ∀ i, ‖ζ i‖ = 1)
    (hfull : ∀ i, leftSupport ⇑(ζ i) = ⊤ ∧ rightSupport ⇑(ζ i) = ⊤)
    (U : ∀ i, L2 (J' i × J (finRotate n i)) ≃ₗᵢ[ℂ] L2 (J' i × J (finRotate n i)))
    (h : applyParties (Z := fun i => J' i × J (finRotate n i))
        (fun i => if Even i.val then (U i).toLinearIsometry.toContinuousLinearMap else 1)
        (fun f => ∏ k, ζ (finRotate n k) ((f k).2, (f (finRotate n k)).1)) =
      applyParties (Z := fun i => J' i × J (finRotate n i))
        (fun i => if Even i.val then 1 else (U i).toLinearIsometry.toContinuousLinearMap)
        (fun f => ∏ k, ζ (finRotate n k) ((f k).2, (f (finRotate n k)).1))) :
    ∀ i, ∃ (A : L2 (J' i) ≃ₗᵢ[ℂ] L2 (J' i)) (B : L2 (J (finRotate n i)) ≃ₗᵢ[ℂ] L2 (J (finRotate n i))),
      ∀ v : L2 (J' i × J (finRotate n i)),
        ⇑(U i v) = tensorApply A.toLinearIsometry.toContinuousLinearMap
          B.toLinearIsometry.toContinuousLinearMap ⇑v := by sorry

end FebitNonlocal
