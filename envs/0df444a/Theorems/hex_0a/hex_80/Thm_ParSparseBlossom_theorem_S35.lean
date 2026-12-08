-- Prove2me | Theorems.hex_0a.hex_80.Thm_ParSparseBlossom_theorem_S35
-- name    : ParSparseBlossom.theorem_S35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:13.075547+00:00
-- url     : https://prove2.me/theorems/0a80320c-8b8e-5e7b-abdb-3a2f73d3f435
-- title:
--   Theorem S35 — average runtime $O(d^3)$ of non-parallel sparse blossom
-- statement:
--   For every $\xi\ge1$ and every bound $W\ge2$ on the scaled edge weights there is $p_{th}>0$ such that for every $0\le p<p_{th}$, every $c_r>0$ and every cost polynomial $P$ with nonnegative coefficients there are $C$ and $d_0\ge2$ such that for every $d\ge d_0$, every $1\le r\le c_rd$, every even weight assignment $w:E\to\{2,\dots,W\}$, every tie-breaking rule and every law $\mu$ with $\mu(N\supseteq S)\le(\xi p)^{|S|}$, global (non-parallel) sparse blossom has average runtime $\mathbb E_\mu[T_{\mathrm{seq}}(N)]\le C\,d^3$, where $T_{\mathrm{seq}}$ sums $P(s(X)+|V(X)|)$ over the extended SB clusters $X$ present when global sparse blossom stops (error clusters with the parameters (S190), $\beta=72w_{\max}$, $\gamma=291w_{\max}$, $\lambda=320$), $s(X)$ the time from which all active detectors of $X$ stay frozen and $|V(X)|$ its number of vertices.
--
--   Differences from the source:
--   - generalization: w(e) = −log q_e with q_e from the location rates (2)-(3), rescaled to even integers (p. 4) → every even weight assignment w : E → {2, 4, …, W}, independent of μ; reason: the probabilistic argument uses only (S2); the paper's weights are an instance whenever W bounds their largest scaled value
--   - reading: w_max and θ = w_max/w_min treated as constants (S220); the threshold depends on them → ∀ W ≥ 2 ∃ p_th: the threshold and the constants may depend on the bound W on the scaled weights; reason: the paper's O(·) and p_th depend on θ and w_max; excluded: weight assignments whose largest scaled weight grows with d
--   - reading: circuit-level local stochastic Pauli model (1) with rate p → every law μ of the faulty-edge set with μ(N ⊇ S) ≤ (ξp)^{|S|}, ξ ≥ 1 arbitrary (S2)-(S3); reason: the Supplementary Information states (S2)-(S3) as the standing assumption of the proofs
--   - reading: "O(d) rounds of syndrome extraction" → every c_r > 0 and every number of rounds 1 ≤ r ≤ c_r d (constants after c_r); reason: O(d) rounds is a window of at most a constant times d rounds; exactly d rounds is the per-round main result
--   - reading: the [[d², 1, d]] rotated surface code memory window (no circuit printed) → the detector graph of ParSparseBlossom.SurfaceCode (Ref. [8]'s circuit with r rounds, X and Z edges, final-readout detectors); reason: the paper builds on Ref. [8] and prints no circuit
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - encoding: expectation of the runtime → avg μ T = Σ_N μ(N) T(N) in [0, ∞], with T = ∞ when a run does not stop or Algorithm 1 does not terminate; reason: Lean convention; on every outcome where the decoder terminates the value is the source's
--   - reading: "average runtime of the non-parallel sparse-blossom decoder" with sequential processing of clusters ((S266), (S272)) → for every polynomial P with nonnegative coefficients, T_seq = Σ over the extended SB clusters X at the stopping time of P(s(X) + |V(X)|); reason: the proof charges each extended SB cluster poly(d^V_k) and adds the costs; quantifying over P covers every polynomial per-cluster cost
--   - reading: O(d³) → ∃ C, d₀ ≥ 2 after p, c_r, P and before d, r, w, the rule and μ; reason: quantifier order of the O(·)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Theorem S35, p. 43

import Mathlib
import Definitions.hex_3e.hex_29.Def_ParSparseBlossom_SurfaceCode
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Theorem S35 (arXiv:2609.12262v1, p. 43), `O(d³)` average runtime of non-parallel sparse
blossom: for every `ξ ≥ 1` and every weight bound `W ≥ 2` there is `p_th > 0` such that for every
`0 ≤ p < p_th`, every `c_r > 0` and every cost polynomial `P` with nonnegative coefficients there
are `C` and `d₀ ≥ 2` such that, for every `d ≥ d₀`, every `1 ≤ r ≤ c_r d`, every even weight
assignment `w : E → {2, …, W}`, every tie-breaking rule and every law `μ` with
`P[N ⊇ S] ≤ (ξp)^{|S|}`, the expected sequential runtime `E_μ[T_seq]` of global sparse blossom
(extended SB clusters with the parameters (S190)) is at most `C d³`. -/
theorem theorem_S35 :
    ∀ ξ : ℝ, 1 ≤ ξ → ∀ Wb : ℕ, 2 ≤ Wb →
    ∃ pth : ℝ, 0 < pth ∧ ∀ p : ℝ, 0 ≤ p → p < pth → ∀ cr : ℝ, 0 < cr →
    ∀ P : Polynomial ℝ≥0, ∃ (C : ℝ) (d₀ : ℕ), 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ nr : ℕ, 1 ≤ nr → (nr : ℝ) ≤ cr * d →
    ∀ w : Sym2 (SVert d nr) → ℝ, SurfWeights d nr Wb w →
    ∀ ρ : EvKey (SVert d nr) → ℕ, IsTieRule ρ →
    ∀ μ : PMF (Set (surfGraph d nr).edgeSet), (surfW d nr w).HasEdgeRate μ (ξ * p) →
      (surfW d nr w).avg μ (fun N => (surfW d nr w).seqRuntime P ρ
        (dEasym (291 * (surfW d nr w).wmax) 320 (surfW d nr w).wmax)
        (bEasym (72 * (surfW d nr w).wmax) 320 (surfW d nr w).wmax) N) ≤
      ENNReal.ofReal (C * (d : ℝ) ^ 3) := by sorry

end ParSparseBlossom
