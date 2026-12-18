-- Prove2me | Theorems.hex_2c.hex_05.Thm_FrictionAuction_theorem_3_1
-- name    : FrictionAuction.theorem_3_1
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:35:13.184464+00:00
-- url     : https://prove2.me/theorems/2c054e6d-9389-5b9b-872c-5bbc2ed3b1a4
-- title:
--   Theorem 3.1 — Algorithm 1 with Algorithm 2's directions terminates finitely
-- statement:
--   Algorithm 1, with the directions of Algorithm 2, terminates in a finite number of iterations: there exist $T$ and a run $P_0=0,\dots,P_T$ of Algorithm 1 whose direction at every price $P_t$ ($t<T$) is the output of Algorithm 2 at $P_t$, every step size finite, ending with $X^*(P_T)=\emptyset$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   - encoding: γ (or ε in Section 7.2) a sufficiently small positive constant with comparisons a₁ + γb₁ > a₂ + γb₂ iff a₁ > a₂ or (a₁ = a₂ and b₁ > b₂) → a + γb is toLex (a, b) in ℝ ×ₗ ℝ (lexicographic order, componentwise addition); dual variables are (ℝ ×ₗ ℝ)-valued; reason: p. 15 defines every comparison involving γ lexicographically and Algorithm 2 represents a + γb by the pair (a, b) (p. 16); this is that model
--   - encoding: Algorithm 1 terminates in a finite number of iterations → there is a complete run of finite length T in which every direction is Algorithm 2's output at the current price; reason: Algorithm 1 with Algorithm 2 is deterministic (unique minimal solution of (D2), unique least upper bound c̄), so the existence of such a run is termination of the algorithm
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 3.1, p. 8

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Theorem 3.1** (Oki and Sato, arXiv:2604.10563v3, Theorem 3.1, p. 8). Algorithm 1 terminates
in a finite number of iterations.

With the directions of Algorithm 2 (Line 2 computes `(X*, d*)` by Algorithm 2), Algorithm 1 run
from `p = 0` reaches `X* = ∅` after finitely many iterations: there are `T` and a complete run
`P 0 = 0, …, P T` with Algorithm 2's direction `D t` at every price `P t`, every step size finite.

**Formalization Note.** Algorithm 1 with Algorithm 2 is deterministic: `D t` is determined by
`P t` (the minimal solution of (D2) is unique) and the step `c̄` is a least upper bound, so the
existence of a complete run with Algorithm 2's directions is termination of the algorithm.
`IsIteration` also requires (LSC) of each direction (Theorem 4.4 proves it). -/
theorem theorem_3_1 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M) :
    ∃ (T : ℕ) (P D : ℕ → M → ℝ), IsRun mk T P D ∧
      ∀ t < T, IsAlg2Output mk (P t) (posSupp (D t)) (D t) := by sorry

end FrictionAuction
