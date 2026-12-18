-- Prove2me | Theorems.hex_46.hex_79.Thm_Moise_covering_induced_pi1_injective
-- name    : Moise.covering_induced_pi1_injective
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:26:41.875063+00:00
-- url     : https://prove2.me/theorems/4679e1cb-2cab-578c-80bf-c45e57bfb0ca
-- title:
--   Covering Maps Induce Injective Homomorphisms on pi_1 (Theorem 24.2)
-- statement:
--   If $g : E \to B$ is a covering map and $e_0 \in E$, then the induced homomorphism $g_* : \pi_1(E, e_0) \to \pi_1(B, g(e_0))$ is injective.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 24, Theorem 24.2, p. 176

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Basic

namespace Moise

theorem covering_induced_pi1_injective {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (g : E → B) (hg : IsCoveringMap g) (e₀ : E) :
    Function.Injective (FundamentalGroup.map ⟨g, hg.continuous⟩ e₀) := by sorry

end Moise
