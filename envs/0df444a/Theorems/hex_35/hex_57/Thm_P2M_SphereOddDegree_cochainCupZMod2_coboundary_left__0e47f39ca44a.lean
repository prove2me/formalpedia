-- Prove2me | Theorems.hex_35.hex_57.Thm_P2M_SphereOddDegree_cochainCupZMod2_coboundary_left__0e47f39ca44a
-- name    : P2M_SphereOddDegree_cochainCupZMod2_coboundary_left__0e47f39ca44a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:08.107607+00:00
-- url     : https://prove2.me/theorems/35579b54-3c8a-5696-9775-007d7acbbef2
-- title:
--   P2 M Sphere Odd Degree cochain Cup ZMod2 coboundary left  0e47f39ca44a: P2 M Sphere Odd Degree cochain Cup ZMod2 coboundary left  0e47f39ca44a
-- statement:
--   **`δη ⌣ ψ` is a coboundary (explicit form).** When `ψ` is a cocycle,
--   `δη ⌣ ψ` equals the degree-relabelled coboundary `cast (δ(η ⌣ ψ))`, exhibiting it
--   explicitly as a coboundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L132-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L132-L138

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem P2M_SphereOddDegree_cochainCupZMod2_coboundary_left__0e47f39ca44a {X : TopCat.{0}} (p q : ℕ)
    (η : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p η) ψ
      = cochainCast (aw_degree_left_succ p q).symm
          (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q η ψ)) := by sorry

alias «SphereOddDegree».«cochainCupZMod2_coboundary_left'» := P2M_SphereOddDegree_cochainCupZMod2_coboundary_left__0e47f39ca44a
