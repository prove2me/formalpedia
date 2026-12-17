-- Prove2me | Theorems.hex_13.hex_25.Thm_OpCharQT_lemma_appB
-- name    : OpCharQT.lemma_appB
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:02.849122+00:00
-- url     : https://prove2.me/theorems/13252b83-f545-5013-a80b-fb6c94b12739
-- title:
--   Lemma (App. IX B): state spaces are compact (corrected: $D$ closed, unit in the relative interior)
-- statement:
--   Let $X$ be a finite-dimensional real vector space (the span of an effect cone $P(n)$), $P\subseteq X$ a closed convex cone spanning $X$, $u\in X$ (the unit $\mathbb 1^{\otimes n}$) a point of the relative interior of $P$, and $D\subseteq X^*$ a closed convex cone of functionals that are nonnegative on $P$. Then the state space
--   $$S=\{\rho\in D\mid\rho(u)=1\}$$
--   is compact.
--
--   Compactness of $S(2)$ is what makes the closure of the teleportation semigroup compact (Lemma 8) and lets limits of teleported states be states (Theorem 18).
--
--   Differences from the source:
--   - correction: "The cone D(n) is closed by definition (Sec. I A)" — Sec. I A requires only the effect cones P(n) to be closed → hypothesis: D is closed; reason: without it the claim fails: X = ℝ², P = {|y| ≤ x}, u = (1, 0), D = {|y| < x} ∪ {0} ⊆ P′ gives S = {(1, y) : |y| < 1}, not closed; excluded: non-closed state cones
--   - correction: "By definition 1^{⊗n} is in the relative interior of P(n)" — Sec. I A states this only for n = 1 → hypothesis: u lies in the relative interior of P; reason: without it the claim fails: P = D = the nonnegative quadrant of ℝ², u = (1, 0) on the boundary gives S = {(1, b) : b ≥ 0}, unbounded; excluded: units on the relative boundary of P(n)
--   - encoding: D(n) ⊆ span(P(n))*, ambient spaces restricted to span(P(n)) → P spans the ambient space X and D ⊆ X*; reason: the proof's own reduction ("restrict the ambient spaces … to span(P(n))* and span(P(n))")
--   - generalization: P(n), D(n) pointed and D(n) generating → pointedness and generation not assumed; reason: the proof does not use them; every GPT state space is an instance
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma (unnumbered, Appendix IX B), p. 17

import Mathlib
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT

set_option autoImplicit false

namespace OpCharQT

/-- Lemma of App. IX B (arXiv:2610.03694v2, p. 17), corrected. Let `X` be a finite-dimensional
real space (the span of the effect cone `P(n)`), `P ⊆ X` a closed convex cone spanning `X`, `u`
(the unit `1^{⊗n}`) in the relative interior of `P`, and `D ⊆ X*` a closed convex cone of
functionals nonnegative on `P`. Then the state space `{ρ ∈ D | ρ(u) = 1}` is compact. -/
theorem lemma_appB {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (P : Set X) (D : Set (X →L[ℝ] ℝ)) (u : X)
    (hP : IsConvexCone P) (hPc : IsClosed P) (hPgen : Submodule.span ℝ P = ⊤)
    (hu : u ∈ intrinsicInterior ℝ P)
    (hD : IsConvexCone D) (hDc : IsClosed D) (hDP : ∀ ρ ∈ D, ∀ e ∈ P, 0 ≤ ρ e) :
    IsCompact {ρ : X →L[ℝ] ℝ | ρ ∈ D ∧ ρ u = 1} := by sorry

end OpCharQT
