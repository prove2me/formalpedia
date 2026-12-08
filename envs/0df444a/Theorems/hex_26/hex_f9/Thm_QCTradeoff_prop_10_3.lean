-- Prove2me | Theorems.hex_26.hex_f9.Thm_QCTradeoff_prop_10_3
-- name    : QCTradeoff.prop_10_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:05.045486+00:00
-- url     : https://prove2.me/theorems/26f99eb7-2d05-5505-bab5-3677d11da231
-- title:
--   Proposition 10.3 — infinite-source trade-off coding with explicit costs (corrected: $m-1\le\max(1,C(d)\epsilon^{-d^2})$)
-- statement:
--   There are a function $C(d)$ and absolute constants $K,K'$ such that the following holds. Let $E=(\Omega,P,\phi)$ be a source on $\mathbb C^d$, $p(\cdot|\cdot):\Omega_A\to\Omega_C$ a Markov kernel and $\epsilon>0$. Then there exists a partition $Z$ of $\Omega_A$ into $m-1\le\max(1,C(d)\epsilon^{-d^2})$ measurable sets, corresponding to an $\epsilon$-fine partition of the state space, such that for every $\delta>0$ and block length $n\ge1$ there is a visible code $(E,D)$ with
--   $$\forall\omega=(\omega_1\dots\omega_n)\in T^Z_{P,\delta}\qquad F\big(|\phi_\omega\rangle\langle\phi_\omega|,(D\circ E)(\omega)\big)\ge1-\frac{4m^2}{\delta^2},$$
--   sending $nS(A:C)+nKm^2\eta(\delta/\sqrt n)+K'm^2\log(n+1)$ classical bits and $nS(A:B|C)+n\big(3dm^2\eta(2\delta m^2/\sqrt n)+3d\eta(\epsilon)\big)+dm\log(n+1)$ quantum bits.
--
--   Differences from the source:
--   - correction: m − 1 < C(d) ε^{-d²} → m − 1 ≤ max(1, C(d) ε^{-d²}); reason: as in Lemma 10.2, from which the partition comes: for large ε the printed bound is below 1 while a partition has at least one piece. The strict inequality becomes ≤ because C(d) is existentially quantified (replace C by 2C)
--   - reading: "a partition Z of Ω_A … corresponding to an ε-fine partition of the state space" → a measurable coarse-graining T : Ω → Fin (m − 1) (Eq. (150)) with nonempty pieces Z_i = ϕ⁻¹(S_i) for pairwise disjoint Borel sets S_i of matrices, every state in S_i within trace distance ε of one state σ_i; reason: the partition is the preimage of the Lemma 10.2 cells; only pieces meeting the image of ϕ are kept (p. 40)
--   - encoding: C(d), K, K′ ("absolute constants") → ∃ C : ℕ → ℝ and ∃ K K′ before the source, kernel, ε, δ and n; reason: C depends only on d, K and K′ on nothing
--   - encoding: block length n → hypothesis 1 ≤ n; reason: η(δ/√n) and T^Z_{P,δ} are defined for n ≥ 1
--   - encoding: "classical bits", "quantum bits" → log₂ d_C and log₂ d_B, compared in [0, ∞]; reason: S(A : C) may be +∞, in which case the classical bound is vacuous
--   - encoding: Markov-kernel encoder Ωⁿ → S(H_B) × Ω_C (Eq. (128)) and the averaged output (131) → a measurable classical-quantum encoding ω̄ ↦ Σ_j p(j|ω̄) ω_{ω̄,j} ⊗ |j⟩⟨j| (the barycenter of the kernel); reason: the decoder is linear, so the fidelity (132) depends on the kernel only through this barycentric state; each such state is the output of a kernel
--   - reading: S(A : B|C) = ∫ q(dj) S(∫ q(dω|j) |ϕ_ω⟩⟨ϕ_ω|) with the Bayesian kernel q(·|j) on Ω → the barycenter of the conditional law of the state ϕ_ω given j (Measure.condKernel of the joint law of (j, ϕ_ω) on Ω_C × S(H)); reason: the integral of ϕ_ω against q(dω|j) is the barycenter of the image law of ϕ under q(·|j); disintegrating on the standard Borel state space needs no assumption on Ω
--   - encoding: measurable ϕ : Ω → P(H) ⊂ S(H) → ϕ : Ω → matrices, each a rank-one projector |v⟩⟨v| of a unit vector, entrywise measurable; reason: the Borel structure of the finite-dimensional state space is that of its entries
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 10.3, p. 41

import Mathlib
import Definitions.hex_2d.hex_6c.Def_QCTradeoff_InfiniteSource

set_option autoImplicit false

open Matrix
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QCTradeoff

/-- **Proposition 10.3** (arXiv:quant-ph/0204038v1, p. 41; corrected: `m − 1 ≤ max(1, C(d) ε^{-d²})`).
There are a function `C(d)` and absolute constants `K, K'` such that for every source `(Ω, P, ϕ)` on
`ℂ^d`, every Markov kernel `p : Ω_A → Ω_C` and every `ε > 0` there is a partition `Z` of `Ω` into
`m − 1 ≤ max(1, C(d) ε^{-d²})` measurable sets, `ε`-fine for the states, such that for every `δ > 0`
and block length `n ≥ 1` some visible code has fidelity `≥ 1 − 4m²/δ²` on every `ω ∈ T^Z_{P,δ}` and
sends `nS(A : C) + nKm²η(δ/√n) + K'm² log(n + 1)` classical bits and
`nS(A : B|C) + n(3dm²η(2δm²/√n) + 3dη(ε)) + dm log(n + 1)` qubits. -/
theorem prop_10_3 : ∃ (C : ℕ → ℝ) (K K' : ℝ), ∀ {Ω H : Type} [MeasurableSpace Ω] [Fintype H]
    [DecidableEq H] (P : Measure Ω) [IsProbabilityMeasure P] (ϕ : Ω → Matrix H H ℂ),
    IsPureSourceMap ϕ → ∀ (e : ClassicalEnc Ω) (ε : ℝ), 0 < ε →
    ∃ (m' : ℕ) (T : Ω → Fin m'), IsFinePartition ϕ ε T ∧
      (m' : ℝ) ≤ max 1 (C (Fintype.card H) * ε ^ (-((Fintype.card H : ℝ) ^ 2))) ∧
      ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 ≤ n → ∃ c : InfCode Ω H n,
        (∀ x ∈ typicalZ P T n δ, 1 - 4 * ((m' + 1 : ℕ) : ℝ) ^ 2 / δ ^ 2 ≤ c.ptFid ϕ x) ∧
        ENNReal.ofReal (Real.logb 2 c.dC) ≤ (n : ℝ≥0∞) * infAC P e +
          ENNReal.ofReal (n * K * ((m' + 1 : ℕ) : ℝ) ^ 2 * eta (δ / Real.sqrt n) +
            K' * ((m' + 1 : ℕ) : ℝ) ^ 2 * Real.logb 2 (n + 1)) ∧
        ENNReal.ofReal (Real.logb 2 c.dB) ≤ (n : ℝ≥0∞) * infABgC P ϕ e +
          ENNReal.ofReal (n * (3 * Fintype.card H * ((m' + 1 : ℕ) : ℝ) ^ 2 *
              eta (2 * δ * ((m' + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt n) + 3 * Fintype.card H * eta ε) +
            Fintype.card H * ((m' + 1 : ℕ) : ℝ) * Real.logb 2 (n + 1)) := by sorry

end QCTradeoff
