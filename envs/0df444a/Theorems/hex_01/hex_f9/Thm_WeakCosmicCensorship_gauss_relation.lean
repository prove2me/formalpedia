-- Prove2me | Theorems.hex_01.hex_f9.Thm_WeakCosmicCensorship_gauss_relation
-- name    : WeakCosmicCensorship.gauss_relation
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T13:55:39.249776+00:00
-- url     : https://prove2.me/theorems/01f97511-0f5b-522c-b019-770bff3df3ba
-- title:
--   The contracted Gauss relation for an embedded slice
-- statement:
--   Let $\iota:\mathbb{R}^3\to M$ be a $C^2$ embedded slice with unit normal $n$ in a Lorentzian chart, and let $h=\iota^*g$ be the induced metric.  Contracting the ambient covariant derivative of the Jacobian once with a Jacobian column gives
--   $$\sum_{A,B}g^{AB}D_a\partial_b\iota_A\,\partial_d\iota_B=\sum_c\Gamma^c{}_{ab}(h)\,h_{cd}.$$
--   The left-hand side is the tangential projection of $D_a\partial_b\iota$; the right-hand side is the induced Christoffel symbol contracted with the induced metric.
--
--   The proof expands the ambient inverse metric in the frame of the three Jacobian columns and the normal, $g^{AB}=J h^{-1}J^{T}-n\,n^{T}$, and uses that the normal is orthogonal to every Jacobian column.  The normal term drops out and the tangential term is the induced Christoffel contraction.  This is the contracted form of the Gauss formula used in the Gauss curvature assembly.
-- source:
--   S. Kobayashi and K. Nomizu, Foundations of Differential Geometry, Vol. II, ch. VII; R. M. Wald, General Relativity (1984), ch. 3.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem gauss_relation {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by sorry
end WeakCosmicCensorship
