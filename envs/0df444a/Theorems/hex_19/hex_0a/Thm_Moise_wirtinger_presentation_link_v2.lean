-- Prove2me | Theorems.hex_19.hex_0a.Thm_Moise_wirtinger_presentation_link_v2
-- name    : Moise.wirtinger_presentation_link_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:54:08.897205+00:00
-- url     : https://prove2.me/theorems/190a4a2d-04db-5950-ac52-726b456b446e
-- title:
--   Wirtinger Presentation of a Link Group (Theorem 15.4)
-- statement:
--   For any polygonal link $L \subset \mathbb{R}^3$ in general position and basepoint $p_0 \in \mathbb{R}^3 \setminus |L|$, there exists a link diagram $D$ whose crossing count equals the number of double points in the $xy$-projection of $L$ such that $\pi_1(\mathbb{R}^3 \setminus |L|, p_0) \cong \mathrm{WirtingerGroup}(D)$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 15, Theorem 15.4, pp. 109–110

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_32.hex_06.Def_Moise_FundamentalGroupLinks_v2

namespace Moise

theorem wirtinger_presentation_link_v2 (L : PolygonalLink) (hgp : L.InGeneralPosition)
    (p₀ : ↥(L.carrierᶜ)) :
    ∃ D : LinkDiagram,
      D.crossings.length = Nat.card {xy : EuclideanSpace ℝ (Fin 2) //
        ∃ p q : EuclideanSpace ℝ (Fin 3),
          p ∈ L.carrier ∧ q ∈ L.carrier ∧ p ≠ q ∧ xyProj p = xy ∧ xyProj q = xy} ∧
      Nonempty (FundamentalGroup (↥(L.carrierᶜ)) p₀ ≃* WirtingerGroup D) := by sorry

end Moise
