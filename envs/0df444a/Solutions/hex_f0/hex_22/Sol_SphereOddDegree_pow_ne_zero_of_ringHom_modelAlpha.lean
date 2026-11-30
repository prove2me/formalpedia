-- Prove2me | solution 1 for SphereOddDegree.pow_ne_zero_of_ringHom_modelAlpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:22:53.516592+00:00
-- url     : https://prove2.me/submissions/09cee5dd-4f52-48e7-a401-ca693a6225d1

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_4a.hex_8d.Thm_SphereOddDegree_modelAlpha_pow_ne_zero


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    (Φ : R →+* RPnCohomologyRingModel n) {a : R} (ha : Φ a = modelAlpha n)
    {k : ℕ} (hk : k ≤ n) : a ^ k ≠ 0 := by
  intro h
  apply modelAlpha_pow_ne_zero n k hk
  rw [← ha, ← map_pow, h, map_zero]
end SphereOddDegree
