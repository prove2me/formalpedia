-- Prove2me | solution 1 for SphereOddDegree.RingHom.map_pow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:57.285341+00:00
-- url     : https://prove2.me/submissions/7690eaea-0c8a-4a0c-b388-a6579b1e9eb7

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
namespace RingHom
theorem _root_.solution {R : Type*} [Semiring R] (φ : R →+* R) {a : R}
    (ha : φ a = a) (n : ℕ) : φ (a ^ n) = a ^ n := by rw [map_pow, ha]
end RingHom
end SphereOddDegree
