-- Prove2me | Theorems.hex_2d.hex_ae.Thm_QTimeLock_lemma_4_1
-- name    : QTimeLock.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:54.279691+00:00
-- url     : https://prove2.me/theorems/2dae1f56-c1bb-577d-957b-f7d9c48501f3
-- title:
--   Lemma 4.1 — correctness of Construction 3.1
-- statement:
--   Construction 3.1 is correct (Definition 2.2), for every family of $[\lambda k,k,\lambda]$-code encoders used by the construction.
--
--   1. For every $\lambda$, every delay $T$ and every $s\in\{0,1\}$,
--   $$\Pr\big[s'=s:\ |Z\rangle\leftarrow\mathrm{PGen}^H(1^\lambda,T,s),\ s'\leftarrow\mathrm{PSolve}^H(1^\lambda,T,|Z\rangle)\big]\ \ge\ 1-\frac{\lambda(2^k-1)}{2^\lambda},\qquad k=k(T).$$
--   2. For every polynomially bounded delay $T(\cdot)$ and every $s\in\{0,1\}$ there is a negligible function $\mathrm{negl}$ with $\Pr[s'=s]\ge1-\mathrm{negl}(\lambda)$ for all $\lambda$.
--
--   In both clauses the probability is over the random oracles, the generator's samples and all measurements, and an abort $\bot$ counts as failure.
--
--   Differences from the source:
--   - reading: 'Theorem 3.1' is correct → Construction 3.1 is correct; reason: the paper prints every environment as 'Theorem'; Theorem 3.1 is Construction 3.1
--   - generalization: C_{λ,k}, an [n,k,d]-code with an efficient encoding algorithm (footnote 4: the repetition code) → any injective linear encoder 𝔽₂ᵏ → 𝔽₂^{λk} whose image is a [λk, k, λ]-code (IsCodeEncoder), required for λ ≥ 1; at λ = 0 the encoder is an arbitrary linear map; reason: the footnote-4 repetition encoder (repEnc) is such an encoder for every λ ≥ 1, so the statement specializes to the instantiated construction; every linear code is encoded by its generator matrix in O(nk) bit operations, so the parenthetical excludes no linear code; for λ = 0 and k ≥ 1 no [0, k, 0]-code exists, so requiring one would make the hypothesis unsatisfiable
--   - generalization: Definition 2.2: for all polynomials T and s, ∃ negl, ∀ λ, Pr[s' = s] ≥ 1 − negl(λ) → additionally clause 1, the explicit bound Pr[s' = s] ≥ 1 − λ(2^k − 1)/2^λ for every λ, T and s; reason: this bound is the one the proof derives (p. 16); clause 2 is Definition 2.2 as stated
--   - generalization: delays T polynomially bounded with T = ω(1) (Section 2.2) → T : ℕ → ℕ polynomially bounded, T = ω(1) not assumed; reason: the correctness bound holds for every T; with T = ω(1) the statement specializes to the source's
--   - reading: the construction, with exact gates in the analysis and a +2^{−λ} finite-gate-set term (footnote 6) → the construction as specified, with exact operations; reason: Construction 3.1 and Definition 2.2 are about the specified algorithm; footnote 6 is an implementation remark over an unspecified gate set, outside the plan
--   - encoding: k(T) = 2⌊log₂(T+1)⌋ − 2 and g = ⌈T/2⌉ − 1 (undefined at T = 0, where k = −2) → natural-number truncation, so k(0) = 0 = k(1) and g(0) = 0 = g(1): T = 0 is treated as T = 1; reason: only the undefined case T = 0 is affected; all T ≥ 1 are unchanged
--   - encoding: H_{i,λ}: {0,1}* → {0,1}^λ and F: {0,1}* → {0,1} → H_i on {0,1}^k × {0,1}^n and F on ({0,1}^k × {0,1}^n)^λ, uniform on the finite function space; reason: the construction only evaluates these inputs; answers elsewhere are independent uniform values an adversary can sample itself
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 13, Lemma 4.1; p. 16, final bound of its proof; p. 9, Definition 2.2

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction

set_option autoImplicit false

open PPADSIS.SubexpSIS

namespace QTimeLock

/-- **Lemma 4.1 (Correctness)** (arXiv:2609.38894v1, p. 13): Construction 3.1 is correct
(Definition 2.2), for every code family of the construction. For every polynomially bounded delay
`T(·)` and every `s ∈ {0,1}` there is a negligible `negl` with `Pr[s' = s] ≥ 1 − negl(λ)` for all `λ`
(an abort counts as failure). The proof's explicit bound `Pr[s' = s] ≥ 1 − λ(2^k − 1)/2^λ`,
`k = k(T)`, is stated as well, for every `λ`, `T` and `s`. -/
theorem lemma_4_1
    (Enc : (lam k : ℕ) → (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (hEnc : ∀ lam k, 1 ≤ lam → IsCodeEncoder (Enc lam k) lam) :
    (∀ (lam T : ℕ) (s : ZMod 2),
      1 - (lam : ℝ) * ((2 : ℝ) ^ kOf T - 1) / (2 : ℝ) ^ lam ≤
        corrProb (Enc lam (kOf T)) T s) ∧
    ∀ T : ℕ → ℕ, PolyBounded T → ∀ s : ZMod 2, ∃ negl : ℕ → ℝ, Negligible negl ∧
      ∀ lam : ℕ, 1 - negl lam ≤ corrProb (Enc lam (kOf (T lam))) (T lam) s := by sorry

end QTimeLock
