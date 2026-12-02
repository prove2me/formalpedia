-- Prove2me | Theorems.hex_18.hex_5a.Thm_UnknownLoads_Refined_poisson_unit_jumps
-- name    : UnknownLoads.Refined.poisson_unit_jumps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:34.645167+00:00
-- url     : https://prove2.me/theorems/185ab5bf-9a35-5dcb-92c1-52e6fbca60ac
-- title:
--   Jumps of a Poisson process have size one almost surely
-- statement:
--   Let $\mathcal N$ be a unit-rate Poisson counting process on $[0,\infty)$: $\mathcal N(0)=0$, its paths are nondecreasing and right-continuous, and its increments over disjoint intervals are independent with $\mathcal N(t)-\mathcal N(s)\sim\mathrm{Poisson}(t-s)$. Then, almost surely, every jump of $\mathcal N$ has size one: for every $x>0$ there is $y\in[0,x)$ with
--
--   $$
--   \mathcal N(x)\le \mathcal N(y)+1 .
--   $$
--
--   Equivalently, $\mathcal N(x)-\mathcal N(x^-)\le 1$ for all $x>0$. This is the standard fact that a Poisson process is a simple point process. In the coupled construction of the source it is the reason why the arrival process $\mathcal N^\lambda_n$ and the departure counts $n\mathcal D_n(i)$ change by at most one task at a time.
--
--   **Formalization Note** The process is `BesbesZeevi.Parametric.PoissonProcess`, specified through its counting paths, the Poisson law of increments and the independence of increments over increasing grids; the left limit is expressed through the existence of an earlier time $y$.
-- source:
--   Standard property of the Poisson process (simplicity); used in Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, Section 5.1.1, pp. 22-25 (events of the coupled construction are simple, part of the set Gamma_0, Proposition 7, pp. 27-28)

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem poisson_unit_jumps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ y ∈ Ico 0 x, N.count x ω ≤ N.count y ω + 1 := by sorry

end UnknownLoads.Refined
