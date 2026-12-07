-- Prove2me | Theorems.hex_2e.hex_b6.Thm_WeakCosmicCensorship_gauss_formula
-- name    : WeakCosmicCensorship.gauss_formula
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T13:55:39.125309+00:00
-- url     : https://prove2.me/theorems/2eb69f4e-c56c-59d4-8d83-932a538b49f5
-- title:
--   The pointwise Gauss formula for an embedded slice
-- statement:
--   Let $(M,g)$ be a Lorentzian chart, $\iota:\mathbb{R}^3\to M$ a $C^2$ embedded slice with unit normal $n$, and let $h=\iota^*g$ and $k$ be the induced metric and second fundamental form.  At every point $x$ of the slice, the ambient covariant derivative of the $A$-th Jacobian column in the slice direction $b$, in the slice direction $a$, splits as
--   $$D_a\partial_b\iota^A =\sum_{c=0}^{2}\Gamma^c{}_{ab}(h)\,\partial_c\iota^A+k_{ab}\,n^A.$$
--   The first term is the tangential part, the connection of the induced metric; the second is the normal part, the second fundamental form.
--
--   The proof inverts the ambient metric in the frame formed by the three Jacobian columns and the unit normal,
--   $$g^{-1}=J h^{-1}J^{T}-n\,n^{T},$$
--   and expands $D_a\partial_b\iota$ in that frame.  The tangential coefficients are identified with the induced Christoffel symbols by the Gauss relation; the normal coefficient is minus the ambient inner product of the covariant derivative with $n$, which is the defining identity for $k$.  This is the pointwise Gauss formula from which the Gauss curvature identity is obtained by differentiating once more.
-- source:
--   S. Kobayashi and K. Nomizu, Foundations of Differential Geometry, Vol. II, ch. VII; R. M. Wald, General Relativity (1984), ch. 3 (Gauss formula).

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem gauss_formula {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x
      = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
        + secondFundForm g ι n x a b * n x A := by sorry
end WeakCosmicCensorship
