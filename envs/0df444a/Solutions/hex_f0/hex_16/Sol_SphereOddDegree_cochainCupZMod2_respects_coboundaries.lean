-- Prove2me | solution 1 for SphereOddDegree.cochainCupZMod2_respects_coboundaries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:17:31.054911+00:00
-- url     : https://prove2.me/submissions/865b089c-a852-4db7-b0b9-b122dea8b319

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_35.hex_57.Thm_P2M_SphereOddDegree_cochainCupZMod2_coboundary_left__0e47f39ca44a
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
import Theorems.hex_3f.hex_b4.Thm_SphereOddDegree_cochainCup_add_left


set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X (p + 1))
    (η : singularCochainGroup (ZMod 2) X p)
    (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCup (p + 1) q (φ + cochainCoboundary (ZMod 2) X p η) ψ
      = cochainCup (p + 1) q φ ψ
        + cochainCast (aw_degree_left_succ p q).symm
            (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q η ψ)) := by
  rw [cochainCup_add_left, cochainCupZMod2_coboundary_left' p q η ψ hψ]
end SphereOddDegree
