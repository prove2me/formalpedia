-- Prove2me | Theorems.hex_3b.hex_16.Thm_Moise_trefoil_group_nonabelian_v2
-- name    : Moise.trefoil_group_nonabelian_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:38:38.340987+00:00
-- url     : https://prove2.me/theorems/3b16db7a-3d68-5939-b7b1-e2c768b68c28
-- title:
--   Non-Commutativity of the Trefoil Knot Group (Theorem 16.6)
-- statement:
--   There exists a polygonal knot $K \subset \mathbb{R}^3$ (the trefoil knot) whose complement fundamental group $\pi_1(\mathbb{R}^3 \setminus |K|, p_0)$ is non-commutative.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 16, Theorem 16.6, pp. 114–115

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_32.hex_06.Def_Moise_FundamentalGroupLinks_v2

namespace Moise

theorem trefoil_group_nonabelian_v2 :
    ∃ (K : PolygonalLink) (p₀ : ↥(K.carrierᶜ)),
      K.components.length = 1 ∧
      ∃ a b : FundamentalGroup (↥(K.carrierᶜ)) p₀, a * b ≠ b * a := by sorry

end Moise
