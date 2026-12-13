-- Prove2me | Theorems.hex_15.hex_56.Thm_HollandLeinhardt_dyad_covariance
-- name    : HollandLeinhardt.dyad_covariance
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:31:59.205495+00:00
-- url     : https://prove2.me/theorems/155688d1-9a3f-5407-9da5-627e64406cf2
-- title:
--   The covariance of two dyad counts
-- statement:
--   Let $X$ be a random digraph on $g$ nodes (arc indicators $X(\omega)_{ij}$, each measurable) under a probability measure $\mu$, and classify each induced subgraph on a set $K$ of nodes by its isomorphism class (`subgraphClass`). Write $H_u$ for the number of subgraphs of the given size in class $u$, $\bar p(u)$ for the average probability of class $u$, and $\bar p_j(u,v)$ for the average joint probability over pairs of node sets sharing $j$ nodes, as in Wasserman–Faust (14.16). For dyad types $u \ne v$,
--   $$\operatorname{Cov}(H_u, H_v) = \binom g2\Big\{-\bar p(u)\bar p(v) + \binom{g-2}{2}\big[\bar p_0(u,v) - \bar p(u)\bar p(v)\big] + 2(g-2)\big[\bar p_1(u,v) - \bar p(u)\bar p(v)\big]\Big\}.$$
--
--   _Role:_ formula (14.18) for $k = 2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L120-L134

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.dyad_covariance {u v : IsoClass 2} (huv : u ≠ v) :
    cov[H 2 (subgraphClass 2 X) u, H 2 (subgraphClass 2 X) v; μ] = g.choose 2 *
      (-(pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u v -
          pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u v -
          pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v)) := by sorry
