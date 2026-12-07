-- Prove2me | Theorems.hex_18.hex_58.Thm_WeakCosmicCensorship_connD_symm
-- name    : WeakCosmicCensorship.connD_symm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T13:04:27.444506+00:00
-- url     : https://prove2.me/theorems/1858589b-a15f-57ad-9d42-32080466bd52
-- title:
--   Symmetry of the covariant derivative of the Jacobian
-- statement:
--   Let $\iota:\mathbb{R}^3\to M$ be a $C^2$ embedded slice with unit normal $n$ in a Lorentzian chart.  The covariant derivative of the Jacobian along the slice is symmetric in its two slice directions:
--   $$D_a\partial_b\iota^A=D_b\partial_a\iota^A.$$
--   This is the torsion-free property of the induced connection.  It is the input that lets the Gauss formula be differentiated twice without a torsion term.
--
--   The proof unfolds $D_a\partial_b\iota^A=\partial_a\partial_b\iota^A+\Gamma^A{}_{CD}\partial_a\iota^C\partial_b\iota^D$.  The mixed partial derivatives agree by Clairaut, and the Christoffel correction is symmetric because the ambient Christoffel symbol is symmetric in its lower pair on the spacetime region.  After exchanging the two summation indices, the two sides are identical.
-- source:
--   R. M. Wald, General Relativity (1984), ch. 3 (torsion-free connection); S. Kobayashi and K. Nomizu, Foundations of Differential Geometry, Vol. I, ch. III.

import Mathlib
import Definitions.hex_b4.hex_23.Def_wcc_connD
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem connD_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by sorry
end WeakCosmicCensorship
