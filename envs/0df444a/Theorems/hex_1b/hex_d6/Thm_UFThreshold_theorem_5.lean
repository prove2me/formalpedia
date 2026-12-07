-- Prove2me | Theorems.hex_1b.hex_d6.Thm_UFThreshold_theorem_5
-- name    : UFThreshold.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:19.044851+00:00
-- url     : https://prove2.me/theorems/1bd6aefb-ae9b-5044-a8f4-e223160420ba
-- title:
--   Theorem 5 — threshold theorem for the greedy decoder (corrected: $p_L\le$ for printed $=$; detector indexing, final-readout detectors)
-- statement:
--   For the $[[d^2,1,d]]$ rotated surface code memory experiment with the syndrome extraction circuit of Supplementary Information S1 under the circuit-level local stochastic Pauli error model, there are constants $p_{\mathrm{th}}>0$, $\eta>0$, $c>0$ and $d_0$, independent of $d$, $p$ and the error distribution, such that:
--
--   1. for every $d\ge d_0$, every $0\le p<p_{\mathrm{th}}$ and every local stochastic Pauli error distribution of rate $p$, the logical error rate of the greedy decoder satisfies
--
--   $$
--   p_L\le\Big(\frac{p}{p_{\mathrm{th}}}\Big)^{c\,d^{\eta}}; \tag{3}
--   $$
--
--   2. for every fixed $0\le p<p_{\mathrm{th}}$, $p_L\to0$ as $d\to\infty$, uniformly over the distributions of rate $p$.
--
--   The greedy decoder may break ties between equally close pairs in any way and may use any shortest path; the decoder fails unless every such run gives the right logical outcome.
--
--   The same error-clustering framework thus gives the greedy decoder a threshold with polynomial effective distance $d^\eta$.
--
--   Differences from the source:
--   - reading: Ω(·) in the exponent → ∃ c > 0 and d₀ with exponent c·(…) for every d ≥ d₀, c and d₀ independent of p and of the distribution; reason: uniformity is available because p_th is existential: the polynomial prefactor of the proof is absorbed by shrinking p_th
--   - reading: 'the circuit-level local stochastic error model' with rate p → every distribution of fault configurations with P[F ⊇ S] ≤ p^{|S|} for every finite set S of locations; the bound holds for all of them; reason: the model is a class of distributions (p. 2-3); locations include every gate and every idle qubit-step
--   - reading: 'the [[d^2,1,d]] rotated surface code' with 'the syndrome extraction circuit' → the S1 circuit, d rounds and a final Z readout, every d ≥ d₀ (odd and even); reason: the paper's concrete instance (Supplementary S1); even d by the rotated layout (p. 15)
--   - correction: detectors (S12): m̂_{f,i} := m_{f,0} if i = 0, m_{f,i−1} + m_{f,i} if i > 0, i ∈ [d] = {1,…,d}; no detector from the final readout → first-round detector m̂_{f,1} = m_{f,1}, and for every Z face a final-readout detector (parity of the face's final data outcomes) ⊕ m_{f,d}; reason: index typo (i ∈ [d] never equals 0); the memory experiment measures all data qubits at the end (p. 2), and without the final detectors a single data X error after round d flips the logical outcome undetected, so p_L ≥ Ω(p)
--   - encoding: data qubits (x, y) ∈ {1,…,d}^2, faces (S2) for odd d → data qubits {0,…,d−1}^2, faces by the rotated rule (corner (x,y) ∈ {−1,…,d−1}^2, X iff x+y odd), all d; reason: (S2) and (S5) use 0-based coordinates (digons D_y(0,2i), r_f = (−1/2, 2i+1/2)); for odd d the rule gives exactly (S2)-(S4), and the paper extends all arguments to even d (p. 15)
--   - encoding: p_L, a probability → outer measure of the failure event under the PMF, compared with ENNReal.ofReal of the bound; log natural; reason: Lean convention; natural log as on p. 9
--   - correction: p_L = (p/p_th)^{Ω(d^η)} → p_L ≤ (p/p_th)^{c d^η}; reason: the theorem says 'upper-bounded by' and the proof (67)-(71) derives an upper bound; '=' is a typo
--   - generalization: 'the greedy decoder' (ties and shortest paths unspecified) → every greedy run, with any tie-breaking and any shortest path, must predict the logical flip; no run counts as failure; reason: the bound for all runs specializes to any particular tie-breaking rule
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Theorem 5, p. 5

import Mathlib
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

namespace UFThreshold

/-- Theorem 5 (arXiv:2602.20238v2, p. 5), threshold theorem for the greedy decoder (with the
printed `=` read as `≤`): there are constants `p_th > 0`, `η > 0`, `c > 0` and `d₀` such that for
every `d ≥ d₀`, every `0 ≤ p < p_th` and every circuit-level local stochastic Pauli error model of
rate `p`, the greedy decoder (every tie-breaking rule, every shortest-path choice) has
`p_L ≤ (p/p_th)^{c d^η}`; and `p_L → 0` as `d → ∞` for every fixed `p < p_th` (3). -/
theorem theorem_5 :
    ∃ pth η c : ℝ, 0 < pth ∧ 0 < η ∧ 0 < c ∧ ∃ d₀ : ℕ,
      (∀ d : ℕ, d₀ ≤ d → ∀ p : ℝ, 0 ≤ p → p < pth →
        ∀ μ : PMF (Config d), IsLocalStochastic μ p →
          greedyLogicalErrorRate μ ≤ ENNReal.ofReal ((p / pth) ^ (c * (d : ℝ) ^ η))) ∧
      (∀ p : ℝ, 0 ≤ p → p < pth → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
        ∀ μ : PMF (Config d), IsLocalStochastic μ p →
          greedyLogicalErrorRate μ ≤ ENNReal.ofReal ε) := by sorry

end UFThreshold
