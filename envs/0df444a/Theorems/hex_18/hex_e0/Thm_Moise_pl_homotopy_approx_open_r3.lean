-- Prove2me | Theorems.hex_18.hex_e0.Thm_Moise_pl_homotopy_approx_open_r3
-- name    : Moise.pl_homotopy_approx_open_r3
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:27:05.22539+00:00
-- url     : https://prove2.me/theorems/18e0014b-edd3-5c68-9805-b5a431054c21
-- title:
--   PL Approximation of Homotopies in Open Sets of R^3 (Theorem 14.7)
-- statement:
--   If $p$ and $q$ are path-homotopic PL closed paths in an open set $U \subseteq \mathbb{R}^3$ based at $p_0$, then there exists a PL path homotopy $H$ from $p$ to $q$ in $U$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 14, Theorem 14.7, p. 99

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

theorem pl_homotopy_approx_open_r3 (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (p₀ : U) (p q : Path p₀ p₀) (hp : IsPLPathIn p) (hq : IsPLPathIn q)
    (heq : Path.Homotopic p q) :
    ∃ H : Path.Homotopy p q, IsPLHomotopyIn H := by sorry

end Moise
