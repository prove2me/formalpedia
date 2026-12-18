-- Prove2me | Theorems.hex_13.hex_d7.Thm_InterferenceDecision_theorem_A_2
-- name    : InterferenceDecision.theorem_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:49.852297+00:00
-- url     : https://prove2.me/theorems/13d7ad00-d3dc-5ae5-b7f7-79c3866ad8bf
-- title:
--   Theorem A.2 — N·V̂ar_N →p V(1)/a + V(0)/(1−a) in a Markov-chain A/B experiment
-- statement:
--   In an A/B experiment on a finite Markov chain (Appendix A.1), suppose $0<a<1$. Then, from any initial distribution, $N\,\widehat{Var}_N\to_p\frac1aV(1)+\frac1{1-a}V(0)$ (33).
--
--   Differences from the source:
--   - encoding: finite state space S, P(·,·|z) irreducible → S a nonempty Fintype; IsStochastic and IsIrreducible (∀ x x', ∃ n, Pⁿ(x,x') > 0) for P(·,·|0), P(·,·|1); φ_a, φ_z the unique invariant distributions; reason: the standing assumptions of Appendix A.1; nonemptiness is implicit in a state space carrying a chain
--   - encoding: the chain X_1, X_2, … with i.i.d. Bernoulli(a) assignments (Appendix A.1) → the law of (X_i, Z_i)_{i≤N}: μ(x_1) Π a^{Z_i}(1−a)^{1−Z_i} Π P(x_i, x_{i+1}|Z_i); reason: same finite-dimensional laws; every statistic is a function of (X_i, Z_i)_{i≤N}
--   - reading: "regardless of the initial distribution" → every probability vector μ on S; reason: as printed
--   - encoding: ĜTE_N, V̂ar_N, T̂_N undefined when N_1 ≤ 1 or N_0 ≤ 1 (p. 12) → value 0 there (Lean's x/0 = 0); reason: the event has probability a^N + (1−a)^N + N(a(1−a)^{N−1} + a^{N−1}(1−a)) → 0, so no limit changes
--   - encoding: ⇒ and →p as N → ∞; N(0, v) → ConvInLaw (E_N[h(f_N)] → ∫ h dN(0,v) for every bounded continuous h) and ConvInProb (P_N(|f_N − c| > ε) → 0 for every ε > 0) over the finite law of the first N observations; N(0, v) = gaussianReal 0 v; reason: the definitions of convergence in distribution and in probability; N(0,0) is the Dirac mass
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem A.2, p. 49

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem A.2** (arXiv:2410.06580v4, Theorem A.2, p. 49). Suppose `0 < a < 1`. Then
`N V̂ar_N →p (1/a) V(1) + (1/(1−a)) V(0)` (33), from an arbitrary initial distribution `μ`. -/
theorem theorem_A_2 {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun N ω => (N : ℝ) * E.var ω) (1 / a * E.V a true + 1 / (1 - a) * E.V a false) := by sorry

end InterferenceDecision
