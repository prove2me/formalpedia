-- Prove2me | Theorems.hex_34.hex_bd.Thm_ParSparseBlossom_theorem_S34
-- name    : ParSparseBlossom.theorem_S34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:09.078483+00:00
-- url     : https://prove2.me/theorems/34bd13a0-ea82-52e7-9f7a-87b1fb239c65
-- title:
--   Theorem S34 (= Theorem 2) — average parallel runtime $\exp[O((\log\log d)(\log\log\log d))]$ for an $O(d)$-round window
-- statement:
--   For every $\xi\ge1$ and every bound $W\ge2$ on the scaled edge weights there is a threshold $p_{th}>0$ such that: for every physical error rate $0\le p<p_{th}$, every $c_r>0$ and all cost polynomials $P,Q$ with nonnegative coefficients there are constants $C$ and $d_0\ge16$ such that for every $d\ge d_0$, every number of rounds $1\le r\le c_rd$, every even weight assignment $w:E\to\{2,4,\dots,W\}$ of the detector graph of the $[[d^2,1,d]]$ rotated surface-code memory window with $r$ rounds, every tie-breaking rule and every law $\mu$ of the faulty-edge set $N$ with $\mu(N\supseteq S)\le(\xi p)^{|S|}$ for all $S\subseteq E$, the parallel sparse-blossom decoder (Algorithm 1 and the hierarchical execution of Algorithm 2 with the parameters (S191), $\beta=72w_{\max}$, $\gamma=291w_{\max}$, $\lambda=320$) has average runtime
--   $$\mathbb E_\mu[T_{P,Q}(N)]\le\exp\big(C\,(\log\log d)(\log\log\log d)\big).$$
--
--   Differences from the source:
--   - generalization: w(e) = −log q_e with q_e from the location rates (2)-(3), rescaled to even integers (p. 4) → every even weight assignment w : E → {2, 4, …, W}, independent of μ; reason: the probabilistic argument uses only (S2); the paper's weights are an instance whenever W bounds their largest scaled value
--   - reading: w_max and θ = w_max/w_min treated as constants (S220); the threshold depends on them → ∀ W ≥ 2 ∃ p_th: the threshold and the constants may depend on the bound W on the scaled weights; reason: the paper's O(·) and p_th depend on θ and w_max; excluded: weight assignments whose largest scaled weight grows with d
--   - reading: circuit-level local stochastic Pauli model (1) with rate p → every law μ of the faulty-edge set with μ(N ⊇ S) ≤ (ξp)^{|S|}, ξ ≥ 1 arbitrary (S2)-(S3); reason: the Supplementary Information states (S2)-(S3) as the standing assumption of the proofs
--   - reading: "O(d) rounds of syndrome extraction" → every c_r > 0 and every number of rounds 1 ≤ r ≤ c_r d (constants after c_r); reason: O(d) rounds is a window of at most a constant times d rounds; exactly d rounds is the per-round main result
--   - reading: the [[d², 1, d]] rotated surface code memory window (no circuit printed) → the detector graph of ParSparseBlossom.SurfaceCode (Ref. [8]'s circuit with r rounds, X and Z edges, final-readout detectors); reason: the paper builds on Ref. [8] and prints no circuit
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: hierarchical execution rule (pp. 10-11, 31): all active processing clusters above the stopping level run concurrently; stopped configurations are inherited, touched ones absorbed → level-sequential execution: at level k each cluster runs from fresh trees on its detection events (those not already in an inherited configuration) together with all configurations inherited from lower levels; touched configurations are absorbed into its stopped configuration; reason: concurrency of different levels changes only the runtime, which the proofs charge level by level ((S236)); detection events shared with a lower-level cluster continue from their inherited state
--   - encoding: expectation of the runtime → avg μ T = Σ_N μ(N) T(N) in [0, ∞], with T = ∞ when a run does not stop or Algorithm 1 does not terminate; reason: Lean convention; on every outcome where the decoder terminates the value is the source's
--   - reading: "average runtime … measured in the classical circuit-depth model" (p. 6, (S235)-(S240)) → for every pair of polynomials P, Q with nonnegative coefficients, T_{P,Q} = Σ_{k=1}^{K} [max_{C ∈ C_k} P(s(C) + |V(C̃)|) + P(b^V_k) Q(log(|V| + 2))]: level-k execution charged by a polynomial in its stopping time and executing-cluster size, level-k clustering by poly(b^V_k) polylog(|V|); levels summed; reason: the circuit-depth model has no formal machine; the proof bounds exactly these quantities ((S235), (S236), (S240)); quantifying over all P, Q covers every implementation whose per-level costs are polynomial in them
--   - reading: exp[O((log log d)(log log log d))] for d above some size → ∃ C, d₀ (d₀ ≥ 16, so that log log log d > 0) after p, c_r, P, Q and before d, r, w, the rule and μ; reason: quantifier order of the O(·) as in the brief; natural logarithms (p. 4)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Theorem S34, p. 40

import Mathlib
import Definitions.hex_3e.hex_29.Def_ParSparseBlossom_SurfaceCode
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Theorem S34 = Theorem 2 (arXiv:2609.12262v1, p. 40, p. 6), quasi-polylogarithmic average
runtime of parallel sparse blossom: for every `ξ ≥ 1` and every bound `W ≥ 2` on the scaled edge
weights there is a threshold `p_th > 0` such that for every physical error rate `0 ≤ p < p_th`,
every `c_r > 0` (windows of `O(d)` rounds) and every pair of cost polynomials `P, Q` with
nonnegative coefficients there are `C` and `d₀ ≥ 16` such that, for every `d ≥ d₀`, every number
`1 ≤ r ≤ c_r d` of rounds, every even weight assignment `w : E → {2, 4, …, W}`, every tie-breaking
rule and every law `μ` of the faulty-edge set with `P[N ⊇ S] ≤ (ξp)^{|S|}`, the expected parallel
runtime `E_μ[T_{P,Q}]` of the parallel sparse-blossom decoder (Algorithms 1 and 2 with the
parameters (S191), `β = 72w_max`, `γ = 291w_max`, `λ = 320`) is at most
`exp(C (log log d)(log log log d))`. -/
theorem theorem_S34 :
    ∀ ξ : ℝ, 1 ≤ ξ → ∀ Wb : ℕ, 2 ≤ Wb →
    ∃ pth : ℝ, 0 < pth ∧ ∀ p : ℝ, 0 ≤ p → p < pth → ∀ cr : ℝ, 0 < cr →
    ∀ P Q : Polynomial ℝ≥0, ∃ (C : ℝ) (d₀ : ℕ), 16 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ nr : ℕ, 1 ≤ nr → (nr : ℝ) ≤ cr * d →
    ∀ w : Sym2 (SVert d nr) → ℝ, SurfWeights d nr Wb w →
    ∀ ρ : EvKey (SVert d nr) → ℕ, IsTieRule ρ →
    ∀ μ : PMF (Set (surfGraph d nr).edgeSet), (surfW d nr w).HasEdgeRate μ (ξ * p) →
      (surfW d nr w).avg μ (fun N => (surfW d nr w).parRuntime P Q ρ
        (dVasym (291 * (surfW d nr w).wmax) 320) (bVasym (72 * (surfW d nr w).wmax) 320)
        ((surfW d nr w).syndrome N)) ≤
      ENNReal.ofReal (Real.exp (C * Real.log (Real.log d) *
        Real.log (Real.log (Real.log d)))) := by sorry

end ParSparseBlossom
