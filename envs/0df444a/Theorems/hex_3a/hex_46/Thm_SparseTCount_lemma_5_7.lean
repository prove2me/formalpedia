-- Prove2me | Theorems.hex_3a.hex_46.Thm_SparseTCount_lemma_5_7
-- name    : SparseTCount.lemma_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:11.575879+00:00
-- url     : https://prove2.me/theorems/3a462482-22b9-531b-a9ee-5a754bb2739c
-- title:
--   Lemma 5.7 — few matrices are block-encodable with expected T count $t$: $|\mathcal F|\le2^{O(n^2+t^2)}$
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $n>0$, $N=2^n$, and let $\mathcal F$ be a finite set of nonzero $N\times N$ matrices, all with Frobenius norm $\Gamma$, such that $\varepsilon<\Gamma/\sqrt N$ and
--   $$\min_{\varphi\in\mathbb R}\|A-e^{i\varphi}A'\|_F>4\sqrt N\,\varepsilon\qquad(A\neq A'\in\mathcal F).\tag{5.1}$$
--   If, for some $\alpha>0$, integer $a_{\mathrm{BE}}\ge0$ and integer $t$, every $A\in\mathcal F$ has an $(\alpha,a_{\mathrm{BE}},\varepsilon)$-block-encoding implemented by an adaptive Clifford+T circuit with expected T count at most $t$, then
--   $$\log_2|\mathcal F|\ \le\ C\,(n^2+t^2).$$
--
--   Differences from the source:
--   - reading: min_{φ∈ℝ} ‖A − e^{iφ}A'‖_F > 4√N ε → ∀ φ ∈ ℝ, 4√N ε < ‖A − e^{iφ}A'‖_F; reason: the minimum of a continuous 2π-periodic function is attained, so the two are equivalent
--   - reading: |F| ≤ 2^{O(n²+t²)} → log₂|F| ≤ C (n² + t²) with C absolute (uniform in α, a_BE, ε, Γ and the workspace); reason: the proof's count of canonical forms is independent of a and a_BE (p. 41)
--   - reading: 'an adaptive Clifford+T circuit implementing an (α, a_BE, ε_BE)-block-encoding'; its expected T count → an adaptive circuit on a_BE + n + w wires whose channel maps X ⊗ |0^w⟩⟨0^w| to U X U† ⊗ |0^w⟩⟨0^w| for a unitary U that is an (α, a_BE, ε)-block-encoding; cost T maximized over inputs with clean workspace; reason: Definition 4.3: 'An adaptive implementation must realize U exactly … Its T count is the expected number of T gates, maximized over input states'; as a channel identity U is fixed up to a global phase, which the proof of Lemma 5.7 allows (φ_A)
--   - encoding: ‖A − α(⟨0^a| ⊗ I)U(|0^a⟩ ⊗ I)‖ ≤ ε → IsBlockEncoding U α ε A: U unitary on a + n qubits (ancillas first) and specNorm (A − α·block U) ≤ ε; reason: Definition 4.3 with the operator norm
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Lemma 5.7, p. 40

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms

/-- Lemma 5.7 (arXiv:2607.28260v2, p. 40). There is an absolute constant `C` such that the
following holds. Let `n > 0`, `N = 2^n`, and let `ℱ` be a finite set of nonzero `N × N` matrices,
all of Frobenius norm `Γ`, with `ε < Γ/√N` and `min_{φ ∈ ℝ} ‖A − e^{iφ} A'‖_F > 4 √N ε` for all
distinct `A, A' ∈ ℱ` (5.1). If for some `α > 0`, integer `a_BE ≥ 0` and integer `t` every `A ∈ ℱ` has
an `(α, a_BE, ε)`-block-encoding realized exactly by an adaptive Clifford+T circuit (any workspace)
with expected T count, maximized over input states, at most `t`, then `log₂ |ℱ| ≤ C (n² + t²)`. -/
theorem lemma_5_7 :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ∀ (ℱ : Finset (Matrix (Qubits n) (Qubits n) ℂ)) (Γ ε α : ℝ) (aBE t : ℕ),
        (∀ A ∈ ℱ, A ≠ 0 ∧ frobNorm A = Γ) →
        ε < Γ / Real.sqrt (2 ^ n) →
        (∀ A ∈ ℱ, ∀ A' ∈ ℱ, A ≠ A' → ∀ φ : ℝ,
          4 * Real.sqrt (2 ^ n) * ε < frobNorm (A - Complex.exp (φ * Complex.I) • A')) →
        0 < α →
        (∀ A ∈ ℱ, ∃ (w : ℕ) (U : Matrix (Qubits (aBE + n)) (Qubits (aBE + n)) ℂ)
            (𝒜 : ACircuit (aBE + n + w)),
            IsBlockEncoding U α ε A ∧ RealizesA 𝒜 U ∧ expTOn 𝒜 (cleanWork (aBE + n) w) ≤ t) →
        Real.logb 2 ℱ.card ≤ C * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2) := by sorry

end SparseTCount
