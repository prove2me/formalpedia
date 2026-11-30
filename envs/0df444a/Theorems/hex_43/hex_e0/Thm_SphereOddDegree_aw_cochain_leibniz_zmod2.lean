-- Prove2me | Theorems.hex_43.hex_e0.Thm_SphereOddDegree_aw_cochain_leibniz_zmod2
-- name    : SphereOddDegree.aw_cochain_leibniz_zmod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:30.07528+00:00
-- url     : https://prove2.me/theorems/43e0570e-98d9-52d3-a841-dde7fe9c8d57
-- title:
--   Sphere Odd Degree: aw cochain leibniz zmod2
-- statement:
--   **Alexander–Whitney cochain Leibniz identity over `ZMod 2`.**
--
--   The cochain coboundary is a derivation for the cup product (over `ZMod 2`, where
--   all Koszul signs are trivial):
--
--   ```text
--   δ(φ ⌣ ψ) = δφ ⌣ ψ + φ ⌣ δψ.
--   ```
--
--   This is the chain-map identity that lets the cup product descend to cohomology. The `δφ ⌣ ψ` term, naturally of degree `(p+1)+q`, and the
--   `φ ⌣ δψ` term, of degree `p+(q+1)`, are transported to degree `(p+q)+1` via the
--   cochain degree cast.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L276-L312
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L276-L312

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.aw_cochain_leibniz_zmod2 {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ)
      = cochainCast (aw_degree_left_succ p q)
          (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p φ) ψ)
        + cochainCast (aw_degree_right_succ p q)
            (cochainCup p (q + 1) φ (cochainCoboundary (ZMod 2) X q ψ)) := by sorry
