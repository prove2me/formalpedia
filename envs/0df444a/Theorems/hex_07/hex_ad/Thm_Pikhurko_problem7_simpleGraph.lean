-- Prove2me | Theorems.hex_07.hex_ad.Thm_Pikhurko_problem7_simpleGraph
-- name    : Pikhurko.problem7_simpleGraph
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:08:50.415577+00:00
-- url     : https://prove2.me/theorems/07ad42fb-d64b-5ef1-ad1b-e4fcf08bdbd4
-- title:
--   Pikhurko’s Problem 7: convergence of the maximum normalized edge count
-- statement:
--   Let $M(n)$ be the maximum attainable edge count of an edge-magic simple graph on $n$ vertices. The normalization is $n^2$, rather than the number of vertex pairs. There is a real constant $c$ such that
--
--   $$\lim_{n\to\infty} M(n)/n^2=c.$$
--
--   This is the convergence question in Oleg Pikhurko’s Problem 7. The statement leaves the numerical value of $c$ unspecified.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/010-pikhurko/Pikhurko.lean#L2912-L2919

import Definitions.hex_c2.hex_95.Def_MounirSy_EdgeMagic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Real.Sqrt

open Filter Pikhurko
open scoped Topology

theorem Pikhurko.problem7_simpleGraph :
    ∃ c : ℝ, Tendsto (fun n : ℕ => ((sSup {m : ℕ | Attainable n m}:ℕ):ℝ)/(n:ℝ)^2)
      atTop (𝓝 c) := by sorry
