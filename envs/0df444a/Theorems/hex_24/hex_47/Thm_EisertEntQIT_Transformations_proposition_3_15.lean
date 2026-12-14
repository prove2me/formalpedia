-- Prove2me | Theorems.hex_24.hex_47.Thm_EisertEntQIT_Transformations_proposition_3_15
-- name    : EisertEntQIT.Transformations.proposition_3_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:05.220261+00:00
-- url     : https://prove2.me/theorems/2447479d-d586-5c31-a3b9-caff23af0646
-- title:
--   Proposition 3.15 — a fixed (probabilistic) ELOCC operation cannot increase the proportion of |ψ⟩⟨ψ| in λ|ψ⟩⟨ψ| + (1−λ)χ above the separability threshold
-- statement:
--   Let $|\psi\rangle$ be a unit vector and $\chi$ a state with $\langle\psi|\chi|\psi\rangle=0$, $\sigma(\lambda)=\lambda|\psi\rangle\langle\psi|+(1-\lambda)\chi$ (Eq. (3.77)), and let $\lambda_0\in(0,1)$ be such that $\sigma(\lambda_0)$ is separable and every $\sigma(\lambda)$ with $\lambda\in(\lambda_0,1]$ is entangled. Let $\omega=|w\rangle\langle w|$ be a pure catalyst state of a finite-dimensional $\mathcal K=\mathcal K_A\otimes\mathcal K_B$, and fix one separable operation with Kraus operators $A_i\otimes B_i$, $A_i$ on $\mathcal H_A\otimes\mathcal K_A$, $B_i$ on $\mathcal H_B\otimes\mathcal K_B$, $\sum_iA_i^\dagger A_i\le1$, $\sum_iB_i^\dagger B_i\le1$ (Eq. (3.79)), that acts on the convex set $\{\sigma(\lambda):\lambda\in[0,1]\}$ as an entanglement-assisted operation on this family: whenever $T(\lambda)=\sum_i(A_i\otimes B_i)(\sigma(\lambda)\otimes\omega)(A_i\otimes B_i)^\dagger$ has non-vanishing trace (probability), $T(\lambda)/\mathrm{tr}\,T(\lambda)=\sigma(\lambda')\otimes\omega$ for some $\lambda'\in[0,1]$ (Eq. (3.78)). Then for every $\lambda\in[\lambda_0,1]$ with $\mathrm{tr}\,T(\lambda)>0$ and every $\rho$ with $T(\lambda)=\mathrm{tr}\,T(\lambda)\,(\rho\otimes\omega)$, $\langle\psi|\rho|\psi\rangle\le\langle\psi|\sigma(\lambda)|\psi\rangle$: the fidelity with $|\psi\rangle\langle\psi|$ is not increased (Eq. (3.85)).
--
--   Differences from the source:
--   - reading: "the fidelity F(σ, |ψ⟩⟨ψ|) cannot be increased under ELOCC with a fixed operation on the convex set {σ(λ): λ ∈ [0, 1]} with a non-vanishing probability" → for one fixed separable operation that maps σ(λ) ⊗ ω, whenever the outcome has positive probability, to σ(λ′) ⊗ ω (normalized), the output fidelity is at most λ for every λ ∈ [λ_0, 1]; reason: §3.4.3 is about increasing the proportion of |ψ⟩⟨ψ| in the mixture (title, p. 71 explanation, Ref. [145]) and the proof concludes f(λ) ≤ 0 on [λ_0, 1) (Eq. (3.85)) from f(λ_0) ≤ 0, i.e. that σ(λ_0) is not mapped to a member with larger weight. Without the family condition the claim is false: N = 2, |ψ⟩ = √0.9|00⟩+√0.1|11⟩, χ = (|01⟩⟨01|+|10⟩⟨10|)/2 (λ_0 = 0.625), single Kraus operator |0⟩⟨0| ⊗ |0⟩⟨0| (identity on K) outputs |00⟩ ⊗ ω with fidelity 0.9 > λ for λ ∈ [0.625, 0.9); for λ < λ_0 preparing σ(λ_0) raises the fidelity, so the claim is about [λ_0, 1]
--   - encoding: ∃ λ_0 ∈ (0,1) with σ(λ_0) separable and every state with a larger weight of |ψ⟩⟨ψ| entangled → σ(λ_0) separable (published MadhokDiscord.IsSeparable) and σ(λ) not separable for λ ∈ (λ_0, 1]; reason: Lean convention; "entangled" means not separable
--   - encoding: Σ_i A_i†A_i ≤ 1_A, Σ_i B_i†B_i ≤ 1_B (Eq. (3.79)) → 1 − Σ_i A_i†A_i and 1 − Σ_i B_i†B_i positive semidefinite; reason: the Loewner order, as printed
--   - generalization: the conclusion on λ ∈ [λ_0, 1) (Eq. (3.85)) → λ ∈ [λ_0, 1]; reason: at λ = 1 the claim is that the output fidelity is ≤ 1, which the family condition gives; the book's range is included
--   - encoding: σ → ρ under ELOCC: a Hilbert space K = K_A ⊗ K_B and a pure state ω with σ ⊗ ω → ρ ⊗ ω under LOCC (Eqs. (3.32)-(3.33)) → ELOCCReach: finite types K_A, K_B, a unit vector w, LOCCReach (σ ⊗ |w⟩⟨w|) (ρ ⊗ |w⟩⟨w|) on (H_A ⊗ K_A) ⊗ (H_B ⊗ K_B); reason: finite-dimensional catalysts, as throughout the chapter; the book's "ω ∈ S(H)" (p. 62) is read ω ∈ S(K)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.15, p. 71

import Mathlib
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.15** (Eisert, arXiv:quant-ph/0610253v1, pp. 71-72, PDF 81-82). Consider
`σ(λ) = λ|ψ⟩⟨ψ| + (1 − λ)χ` (Eq. (3.77)) with `⟨ψ|χ|ψ⟩ = 0`, and let `λ_0 ∈ (0, 1)` be such that
`σ(λ_0)` is separable and every `σ(λ)` with a larger weight `λ ∈ (λ_0, 1]` of `|ψ⟩⟨ψ|` is
entangled. Fix a pure catalyst `ω = |w⟩⟨w|` of `K = K_A ⊗ K_B` and one (not necessarily
trace-preserving) separable operation with Kraus operators `A_i ⊗ B_i`, `A_i` on `H_A ⊗ K_A`,
`B_i` on `H_B ⊗ K_B`, `Σ_i A_i†A_i ≤ 1`, `Σ_i B_i†B_i ≤ 1` (Eq. (3.79)), which on the convex set
`{σ(λ) : λ ∈ [0, 1]}` acts as an entanglement-assisted operation on this family: whenever the
outcome has non-vanishing probability, the normalized output (Eq. (3.78)) is `σ(λ') ⊗ ω` for some
`λ' ∈ [0, 1]` (the catalyst is returned and the output is again a mixture of `|ψ⟩⟨ψ|` and `χ`). Then for every `λ ∈ [λ_0, 1]` with non-vanishing
probability the fidelity with `|ψ⟩⟨ψ|` is not increased: the output `ρ ⊗ ω` has
`⟨ψ|ρ|ψ⟩ ≤ ⟨ψ|σ(λ)|ψ⟩` (Eq. (3.85)). -/
theorem proposition_3_15 {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1)
    (χ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (hχ : IsDensityMatrix χ)
    (hψχ : fidPure χ ψ = 0) (t0 : ℝ) (ht0 : 0 < t0 ∧ t0 < 1)
    (hsep : MadhokDiscord.IsSeparable ((t0 : ℂ) • pureDensity ψ + ((1 - t0 : ℝ) : ℂ) • χ))
    (hent : ∀ t : ℝ, t0 < t → t ≤ 1 →
      ¬ MadhokDiscord.IsSeparable ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ))
    {ka kb : Type} [Fintype ka] [DecidableEq ka] [Fintype kb] [DecidableEq kb]
    (w : EuclideanSpace ℂ (ka × kb)) (hw : ‖w‖ = 1) (K : ℕ)
    (A : Fin K → Matrix (Fin N × ka) (Fin N × ka) ℂ)
    (B : Fin K → Matrix (Fin N × kb) (Fin N × kb) ℂ)
    (hA : (1 - ∑ i, (A i)ᴴ * A i).PosSemidef) (hB : (1 - ∑ i, (B i)ᴴ * B i).PosSemidef)
    (hfam : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 < (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
        (pureDensity w))).trace.re →
      ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1 ∧
        sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ) (pureDensity w)) =
          (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
            (pureDensity w))).trace •
          catTensor ((t' : ℂ) • pureDensity ψ + ((1 - t' : ℝ) : ℂ) • χ) (pureDensity w)) :
    ∀ t : ℝ, t0 ≤ t → t ≤ 1 →
      0 < (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
        (pureDensity w))).trace.re →
      ∀ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
        sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ) (pureDensity w)) =
          (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
            (pureDensity w))).trace • catTensor ρ (pureDensity w) →
        fidPure ρ ψ ≤ fidPure ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ) ψ := by sorry

end EisertEntQIT.Transformations
