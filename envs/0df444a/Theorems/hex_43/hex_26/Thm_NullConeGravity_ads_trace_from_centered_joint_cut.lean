-- Prove2me | Theorems.hex_43.hex_26.Thm_NullConeGravity_ads_trace_from_centered_joint_cut
-- name    : NullConeGravity.ads_trace_from_centered_joint_cut
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:09:26.728143+00:00
-- url     : https://prove2.me/theorems/43263d78-8493-429e-8bb4-ae9b80412c64
-- title:
--   AdS Eq. (5.44)–(5.45) — Finite thermal mass from the directed joint-cut limit
-- statement:
--   Let $w_i\geq 0$ be thermal weights and let $v_a$ be normalized nonnegative weights on finitely many area labels. For an area band with probability $0<p<1$, suppose the centered sum of $w_i v_a(\mathbf 1_I(a)-p)$ over all finite sets of pairs $(i,a)$ converges to zero in the inclusion order. Then $w$ is summable. The proof enlarges a sufficiently late cut using only unused energy labels at one positive-weight area label outside the band.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (5.44)–(5.45). https://arxiv.org/html/2611.34924v1#S5.E44

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Filter
open scoped BigOperators Topology

theorem NullConeGravity.ads_trace_from_centered_joint_cut {ι Area : Type*} [Fintype Area] [DecidableEq Area]
    (w : ι → ℝ) (v : Area → ℝ) (band : Finset Area)
    (nonnegative : ∀ i, 0 ≤ w i) (vNonnegative : ∀ a, 0 ≤ v a)
    (normalization : ∑ a, v a = 1)
    (nontrivial : 0 < (∑ a ∈ band, v a) ∧ (∑ a ∈ band, v a) < 1)
    (jointLimit : Tendsto (fun S : Finset (ι × Area) =>
      ∑ z ∈ S, w z.1 * v z.2 * ((if z.2 ∈ band then 1 else 0) - ∑ a ∈ band, v a))
      atTop (𝓝 (0 : ℝ))) :
    Summable w := by sorry
