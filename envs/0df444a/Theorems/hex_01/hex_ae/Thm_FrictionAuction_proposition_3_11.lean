-- Prove2me | Theorems.hex_01.hex_ae.Thm_FrictionAuction_proposition_3_11
-- name    : FrictionAuction.proposition_3_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:15.5763+00:00
-- url     : https://prove2.me/theorems/01ae5385-5399-55a6-989f-c01df3a68183
-- title:
--   Proposition 3.11 — no set is ever under-demanded during Algorithm 1
-- statement:
--   Throughout the execution of Algorithm 1 no set is under-demanded: for every partial run with (LSC) directions (its first $T$ iterations) and every price on its path — the iteration prices $P_0,\dots,P_T$ and every $P_t+\theta(P_{t+1}-P_t)$, $\theta\in[0,1]$, $t<T$ — we have $U(X;\cdot)\ge0$ for every $X\subseteq M$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   - generalization: executions of Algorithm 1, whose Line 2 takes d* from Algorithm 2 → every run whose directions satisfy (LSC) at each iteration; reason: the paper's proof uses only (LSC) (p. 13: 'our argument relies solely on (LSC)'); Algorithm 2's directions satisfy (LSC) by Theorem 4.4, so the paper's statement is the special case
--   - encoding: throughout the execution of Algorithm 1 → at every price on the path of every partial run (iteration prices and every point of every iteration's segment); reason: an execution, finished or not, is a partial run; its path is the union of the segments
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 3.11, p. 13

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

namespace FrictionAuction

/-- **Proposition 3.11** (Oki and Sato, arXiv:2604.10563v3, Proposition 3.11, p. 13). Throughout
the execution of Algorithm 1, no set is under-demanded.

For every partial run of Algorithm 1 with (LSC) directions (the first `T` iterations), and every
price on its path — the iteration prices `P 0, …, P T` and every price
`P t + θ (P (t+1) − P t)`, `θ ∈ [0, 1]`, on the segment of iteration `t < T` — `U(X; ·) ≥ 0`
for every `X ⊆ M`.

**Formalization Note.** "Throughout the execution" covers every intermediate price of every
iteration and every execution, finished or not, hence partial runs. -/
theorem proposition_3_11 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (T : ℕ) (P D : ℕ → M → ℝ) (hrun : IsPartialRun mk T P D) :
    (∀ t ≤ T, ∀ X : Finset M, 0 ≤ underDemand mk X (P t)) ∧
      ∀ t < T, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : Finset M,
        0 ≤ underDemand mk X (P t + θ • (P (t + 1) - P t)) := by sorry

end FrictionAuction
