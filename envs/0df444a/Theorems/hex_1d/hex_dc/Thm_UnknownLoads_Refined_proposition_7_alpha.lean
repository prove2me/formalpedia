-- Prove2me | Theorems.hex_1d.hex_dc.Thm_UnknownLoads_Refined_proposition_7_alpha
-- name    : UnknownLoads.Refined.proposition_7_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:51.450452+00:00
-- url     : https://prove2.me/theorems/1ddc64e5-1433-5fd8-8277-cadbcc82bbdc
-- title:
--   Proposition 7 under $\alpha_n<1-1/n$: the set $\Omega_T$ of nice sample paths has probability one
-- statement:
--   Consider the coupled sequence of systems of Section 5.1.1 with control parameters $\alpha_n\in(0,1)$ such that
--   $$
--   \alpha_n<1-\frac1n\qquad\text{for all sufficiently large } n .
--   $$
--   Then there exist a positive constant $B_T\in\mathbb N$ and a set $\Omega_T$ of probability one such that every $\omega\in\Omega_T$ is a nice sample path. That is, $\omega$ satisfies the standing initial assumptions, the equations (9a)–(9b) with simple events for every $n\ge1$, and the relative compactness property of Proposition 4, together with the following:
--
--   (a) there exists $n_T(\omega)$ such that
--   $$
--   q_n(\omega,t,B_T+1)=0\quad\text{and}\quad \ell_n(\omega,t)\le B_T\qquad\text{for all } t\in[0,T],\ n\ge n_T(\omega);
--   $$
--
--   (b) for all $\gamma\in[0,1/2)$,
--   $$
--   \lim_{n\to\infty}q_n(0)=q(0),\qquad \lim_{n\to\infty}\sup_{t\in[0,T]}n^\gamma\Big|\frac1n\mathcal N^\lambda_n(t)-\int_0^t\lambda(s)\,ds\Big|=0,
--   $$
--   $$
--   \lim_{n\to\infty}\sup_{t\in[0,\mu iT]}n^\gamma\Big|\frac1n\mathcal N_i(nt)-t\Big|=0\qquad\text{for all } i\ge1 .
--   $$
--
--   This is Proposition 7 of the source, which collects the probability-one properties used in all subsequent pathwise arguments, under the condition on $\alpha_n$ that Lemma 5 needs.
--
--   **Formalization Note** The conclusion is `System.IsNicePath B_T ω` for almost every $\omega$. The hypothesis on $\alpha_n$ is the one under which the source's proof of Lemma 5 (via Remark 2) is valid; it holds in Theorem 2, where $n^{\gamma_0}(1-\alpha_n)$ is bounded away from zero.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, Proposition 7, pp. 27-28 (with Lemma 5, pp. 26-27, Lemma 6, p. 27, Proposition 4, p. 25)

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem proposition_7_alpha (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℕ → ℝ} (sys : System D Ω P α) (hα : ∀ᶠ n : ℕ in atTop, α n < 1 - 1 / (n : ℝ)) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂P, sys.IsNicePath BT ω := by sorry

end UnknownLoads.Refined
