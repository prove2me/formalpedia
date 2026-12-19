-- Prove2me | Theorems.hex_21.hex_51.Thm_Moise_fundamentalGroup_unlink_v2
-- name    : Moise.fundamentalGroup_unlink_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:05:03.901772+00:00
-- url     : https://prove2.me/theorems/21510fe2-4905-5036-87c1-4405e1ef0fb9
-- title:
--   Fundamental Group of a k-Component Unlink (Theorem 16.4)
-- statement:
--   If $L \subset \mathbb{R}^3$ is a $k$-component polygonal link whose components are the boundaries of pairwise disjoint polyhedral $2$-cells, then $\pi_1(\mathbb{R}^3 \setminus |L|, p_0) \cong F_k$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 16, Theorem 16.4, p. 113

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_32.hex_06.Def_Moise_FundamentalGroupLinks_v2

namespace Moise

theorem fundamentalGroup_unlink_v2 (L : PolygonalLink) (k : ℕ)
    (hlen : L.components.length = k)
    (hcells : ∃ D : Fin k → EuclideanComplex 3,
      Pairwise (fun i j => Disjoint (D i).polyhedron (D j).polyhedron) ∧
      ∀ i : Fin k, (D i).IsFinite ∧
        ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ (D i).polyhedron),
          ∃ P ∈ L.components,
            P.carrier = Subtype.val '' (φ '' {x | x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}))
    (p₀ : ↥(L.carrierᶜ)) :
    Nonempty (FundamentalGroup (↥(L.carrierᶜ)) p₀ ≃* FreeGroup (Fin k)) := by sorry

end Moise
