-- Prove2me | Theorems.hex_44.hex_dd.Thm_UnknownLoads_Refined_remark_2
-- name    : UnknownLoads.Refined.remark_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:03:50.312392+00:00
-- url     : https://prove2.me/theorems/44dd23b0-33a6-5c1b-9275-c93a66d8b1b5
-- title:
--   Remark 2: $q_n(t,h_n(t))<1$ is preserved over time (for $\alpha_n<1-1/n$)
-- statement:
--   Remark 2 of the paper, for the refined learning scheme (9a)–(9b).
--
--   Fix an outcome $\omega$ and $n\ge1$, and suppose that $(q_n,\ell_n)$ solves (9a)–(9b) on $[0,T]$ at $\omega$, that events are simple at $\omega$ (arrivals and departures happen one at a time), and that $n\,q_n(0,i)\in\mathbb N$ for all $i$. Write $h_n(t)=\ell_n(t)+\Delta$. Assume that the control parameter satisfies
--
--   $$
--   \alpha_n<1-\frac1n .
--   $$
--
--   If at some time $s\in[0,T]$ strictly fewer than $n$ server pools have at least $h_n(s)$ tasks, i.e. $q_n(s,h_n(s))<1$, then this property is preserved at every later time:
--
--   $$
--   q_n\big(t,\ell_n(t)+\Delta\big)<1\qquad\text{for all } t\in[s,T].
--   $$
--
--   As a consequence, after time $s$ every new task is dispatched to a server pool with at most $h_n-1$ tasks. The hypothesis $\alpha_n<1-1/n$ holds for all large $n$ under the standing assumption $n^{\gamma_0}(1-\alpha_n)\ge\kappa>0$ of Theorem 2; without it a threshold decrease triggered when exactly one pool has fewer than $\ell_n$ tasks can leave all pools with at least $h_n$ tasks.
--
--   **Formalization Note** $q_n$ and $\ell_n$ are `System.q` and `System.ℓ`; the hypotheses are the equations `Solves`, `SimpleEvents`, and the integrality of the initial occupancy state (part of `InitAt`).
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, arXiv:2012.10142v3, Section 3.2, Remark 2, p. 11; equations (9a)-(9b), Section 5.1.1, pp. 22-23

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem remark_2 (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) (ω : Ω) (n : ℕ) (hn : 1 ≤ n)
    (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T)
    (hq : sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1) :
    sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by sorry

end UnknownLoads.Refined
