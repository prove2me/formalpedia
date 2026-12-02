-- Prove2me | Theorems.hex_36.hex_f1.Thm_UnknownLoads_Refined_lemma_5_alpha
-- name    : UnknownLoads.Refined.lemma_5_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:50.982839+00:00
-- url     : https://prove2.me/theorems/36f1ddbe-35bc-592a-a9d4-8559ff2edb23
-- title:
--   Lemma 5 under $\alpha_n<1-1/n$: $q_n(t,B_T+1)=0$ and $\ell_n(t)\le B_T$ on $[0,T]$ eventually, a.s.
-- statement:
--   Consider the coupled sequence of systems of Section 5.1.1 with control parameters $\alpha_n\in(0,1)$, and assume that
--   $$
--   \alpha_n<1-\frac1n\qquad\text{for all sufficiently large } n .
--   $$
--   Then there exists a positive constant $B_T\in\mathbb N$ such that, with probability one,
--   $$
--   q_n(t,B_T+1)=0\quad\text{and}\quad \ell_n(t)\le B_T\qquad\text{for all } t\in[0,T]
--   $$
--   and all sufficiently large $n$.
--
--   This is Lemma 5 of the source, which provides uniform-in-time upper bounds for the number of tasks sharing a server pool and for the threshold; it yields property (a) of Proposition 7.
--
--   **Formalization Note** The proof of Lemma 5 in the source starts from Remark 2 (the invariant $q_n(h_n)<1$ is preserved over time), and the argument of Remark 2 requires $\alpha_n<1-1/n$: if $\alpha_n\ge1-1/n$, a single departure from a full column $\ell_n$ already triggers a decrease of the threshold, after which the column $h_n$ may be full. In the main results this condition holds for all large $n$ because $n^{\gamma_0}(1-\alpha_n)$ is bounded away from zero, so it is stated here as an explicit hypothesis.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, Lemma 5, pp. 26-27 (proof uses Remark 2, p. 18)

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem lemma_5_alpha (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) (hα : ∀ᶠ n : ℕ in atTop, α n < 1 - 1 / (n : ℝ)) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT := by sorry

end UnknownLoads.Refined
