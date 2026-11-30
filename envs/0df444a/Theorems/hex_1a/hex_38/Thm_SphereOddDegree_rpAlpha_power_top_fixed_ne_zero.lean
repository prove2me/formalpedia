-- Prove2me | Theorems.hex_1a.hex_38.Thm_SphereOddDegree_rpAlpha_power_top_fixed_ne_zero
-- name    : SphereOddDegree.rpAlpha_power_top_fixed_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:57:12.872134+00:00
-- url     : https://prove2.me/theorems/1a3876e7-b863-4245-9978-84a81b20c1d5
-- title:
--   Sphere Odd Degree: rp Alpha power top fixed ne zero
-- statement:
--   **Conditional final-theorem package, in the actual cohomology.** Given the
--   bridge `Φ` and a degree-one class `α = Φ.alpha` fixed by the pullback of a
--   descended odd self-map `fbar = inducedOnRP f hf`, the top cup power `αⁿ ∈ Hⁿ(RPⁿ; F₂)`
--   is simultaneously **fixed** by `fbar^*` and **nonzero**. This is exactly the
--   shape consumed by the final odd-degree comparison: `fbar^*(α) = α` forces
--   `fbar^*(αⁿ) = αⁿ`, while `αⁿ ≠ 0` makes that identity nontrivial.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L121-L126
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L121-L126

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.rpAlpha_power_top_fixed_ne_zero {n : ℕ} (Φ : RPnCohomologyToModelHom n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (ha : (inducedOnRPPullback f hf 1).hom Φ.alpha = Φ.alpha) :
    (inducedOnRPPullback f hf n).hom (cupPowZMod2 Φ.alpha n) = cupPowZMod2 Φ.alpha n
      ∧ cupPowZMod2 Φ.alpha n ≠ 0 := by sorry
