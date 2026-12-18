-- Prove2me | Theorems.hex_3c.hex_28.Thm_CalibMechDesign_poolFiniteBeliefs
-- name    : CalibMechDesign.poolFiniteBeliefs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:41.470313+00:00
-- url     : https://prove2.me/theorems/3c28be21-a944-5665-b159-13b79bc61c6b
-- title:
--   Pooling allocation rules at coincident posterior beliefs
-- statement:
--   Suppose a finite label $k$ has probability $w_k$, posterior $\mu_k$, and direct rule $r_k$. Assume the mean posterior is $p$ and each positive-weight rule is feasible at its belief, where the feasible set of rules is convex. Then a Bayes-plausible two-stage mechanism implements
--   $$v(a,t,\omega)=f(t\mid\omega)\sum_k w_k\mu_k(\omega)r_k(a\mid t).$$
--
--   Labels can coincide in their posterior while carrying different rules.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix B, posterior conditioning after (B.2), and Appendix C.1, construction (C.17)–(C.20), finite-label case.

import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static
open CalibMechDesign Finset MeasureTheory Set
open scoped ENNReal

theorem CalibMechDesign.poolFiniteBeliefs {Ω Θ A K : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype K]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Ω → Θ → ℝ) (a0 : A)
    (C : Belief Ω → (Θ → A → ℝ) → Prop) (hc : ∀ μ, Convex ℝ {r | C μ r})
    (w : K → ℝ) (hw : w ∈ stdSimplex ℝ K) (μ : K → Belief Ω) (r : K → Θ → A → ℝ)
    (hr : ∀ k t, r k t ∈ stdSimplex ℝ A) (hgood : ∀ k, 0 < w k → C (μ k) (r k))
    (hprior : ∀ ω, ∑ k, w k * (μ k).val ω = p ω) :
    TwoStageImplementableWith p f C (fun a t ω => f ω t * ∑ k, w k * ((μ k).val ω * r k t a)) := by sorry
