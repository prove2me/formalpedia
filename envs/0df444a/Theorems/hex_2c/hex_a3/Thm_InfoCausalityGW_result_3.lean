-- Prove2me | Theorems.hex_2c.hex_a3.Thm_InfoCausalityGW_result_3
-- name    : InfoCausalityGW.result_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:02.952518+00:00
-- url     : https://prove2.me/theorems/2ca38255-1e25-53ad-b701-5bdc01d5d25a
-- title:
--   Result 3 — insufficiency of general IC: a convex set S ⊇ L with S ⊆ IC_∞ containing P* ∉ Q_c
-- statement:
--   There is a set of correlations $S(3,2)$ (a convex set of non-signalling $(3,3,2,2)$ behaviours containing the local set) with $S(3,2)\subseteq IC_\infty(3,2)$ — every finite family of independent boxes from it satisfies information causality for every database length and every protocol — and a behaviour $P^*\in S(3,2)$ with $P^*\notin Q_c$ (7).
--
--   Differences from the source:
--   - reading: "a set of correlations S(3,2)" → a set S of non-signalling behaviours, convex and containing the local set L; reason: Sec. II's convention "a set S of nonlocal boxes (containing the local set)" and convexity of S(3,2) (Fig. 2, Sec. VI); without them the existential is trivial with S = {P*}
--   - reading: S(3,2) ⊆ IC_∞ → ICSet S: every finite family of independent, possibly different, boxes from S satisfies IC for every n; reason: Sec. II defines satisfaction of IC by a set via "any number of independent boxes from this set"; Theorem 4 proves this set form
--   - reading: P ∈ IC_n: copies of P satisfy Eq. (2), Σ_s I(R_s : G_s) ≤ I(R, X, A : M'), independent uniform database → the correlated-input form (22) Σ_s I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M') for every database law, general protocols; reason: Sec. IV: "by the IC inequality we will refer to Eq. (22)"; for independent entries it implies Eq. (2), so the Lean membership is the paper's (stronger) reading
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Result 3, p. 4

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Result 3** (Insufficiency of general IC; arXiv:2610.06604v1, p. 4). There is a convex set `S`
of `(3, 3, 2, 2)` non-signalling behaviours containing the local set, with `S ⊆ IC_∞` (every
finite family of independent boxes from `S` satisfies information causality for every database
length and every protocol), and a behaviour `P* ∈ S` with `P* ∉ Q_c` (7). -/
theorem result_3 :
    ∃ S : Set (Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2)),
      (∀ P ∈ S, IsNonSignaling P) ∧ Convex ℝ S ∧ LocalSet ⊆ S ∧ ICSet S ∧
      ∃ P ∈ S, P ∉ QuantumCommuting := by sorry

end InfoCausalityGW
