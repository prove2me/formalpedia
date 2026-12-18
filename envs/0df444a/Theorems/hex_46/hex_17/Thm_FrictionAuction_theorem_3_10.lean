-- Prove2me | Theorems.hex_46.hex_17.Thm_FrictionAuction_theorem_3_10
-- name    : FrictionAuction.theorem_3_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:06.338176+00:00
-- url     : https://prove2.me/theorems/4617545e-ea3e-56d8-8457-0e81686253ed
-- title:
--   Theorem 3.10 — characterization of (LSC)
-- statement:
--   Let $p\in\mathbb R^M_+$, $X^*$ the minimal maximally over-demanded set at $p$, and $d\in\mathbb R^M_+$ with $\operatorname{supp}^+(d)=X^*$. There is $\delta>0$ such that for any $\varepsilon\in(0,\delta)$ the following are equivalent:
--   (a) $d$ satisfies (LSC);
--   (b) $X^*$ is the unique minimizer of $s(X)+\check\rho(X^*\setminus X;p+\varepsilon d)$ among all $X\subseteq X^*$;
--   (c) $s(X)<\check\rho(X;p+\varepsilon d)$ for every nonempty $X\subseteq X^*$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - reading: for any ε ∈ (0, δ), with δ fixed implicitly so that Lemma 3.7 holds (p. 11) → ∃ δ > 0, ∀ ε ∈ (0, δ); reason: the paper fixes δ once and for all; its choice in the proof of Lemma 3.7 (eq. (26), p. 35) also keeps every slope of q_ij constant along the segment, which the conclusion needs
--   - encoding: X* is the unique minimizer of f(X) = s(X) + ρ̌(X* ∖ X; p + εd) over X ⊆ X* → f(X*) < f(X) for every X ⊆ X*, X ≠ X*; reason: X* is a candidate, so being the unique minimizer is exactly this strict inequality
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 3.10, p. 12

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

namespace FrictionAuction

/-- **Theorem 3.10** (Oki and Sato, arXiv:2604.10563v3, Theorem 3.10, p. 12). Let `p ∈ ℝ^M_+`,
`X*` the minimal maximally over-demanded set at `p`, and `d ∈ ℝ^M_+` with `supp⁺(d) = X*`. There
is `δ > 0` such that for every `ε ∈ (0, δ)` the following are equivalent:
(a) `d` satisfies (LSC) at `p`;
(b) `X*` is the unique minimizer of `s(X) + ρ̌(X* ∖ X; p + εd)` among all `X ⊆ X*`;
(c) `s(X) < ρ̌(X; p + εd)` for every nonempty `X ⊆ X*`.

**Formalization Note.** "For any ε ∈ (0, δ)" with `δ` the one fixed after Lemma 3.7 (p. 11) is
`∃ δ > 0, ∀ ε ∈ (0, δ)`. (b) "unique minimizer" is: `f(X*) < f(X)` for every `X ⊆ X*`,
`X ≠ X*`. -/
theorem theorem_3_10 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hd : ∀ j, 0 ≤ d j) (Xs : Finset M)
    (hXs : IsMinMaxOverDemanded mk p Xs) (hsupp : posSupp d = Xs) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (LSC mk p d ↔
        ∀ X ⊆ Xs, X ≠ Xs →
          setSum mk.s Xs + rankMinTot mk (Xs \ Xs) (p + ε • d) <
            setSum mk.s X + rankMinTot mk (Xs \ X) (p + ε • d)) ∧
      ((∀ X ⊆ Xs, X ≠ Xs →
          setSum mk.s Xs + rankMinTot mk (Xs \ Xs) (p + ε • d) <
            setSum mk.s X + rankMinTot mk (Xs \ X) (p + ε • d)) ↔
        ∀ X ⊆ Xs, X.Nonempty → setSum mk.s X < rankMinTot mk X (p + ε • d)) := by sorry

end FrictionAuction
