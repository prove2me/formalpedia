-- Prove2me | Theorems.hex_14.hex_3b.Thm_SphereOddDegree_oddMap_degree_odd_of_ringBridge_of_modTwoTopClassComparison
-- name    : SphereOddDegree.oddMap_degree_odd_of_ringBridge_of_modTwoTopClassComparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:23:28.237638+00:00
-- url     : https://prove2.me/theorems/143b7c8e-262a-5e61-8512-10aa18298b62
-- title:
--   Sphere Odd Degree: odd Map degree odd of ring Bridge of mod Two Top Class Comparison
-- statement:
--   **Final odd-map degree theorem from the single comparison + the single ring
--   bridge.** Combines the two reductions: the RPⁿ top-class story is reduced to one
--   ring bridge `Φ : RPnCohomologyToModelHom n`, and the sphere/degree story to the
--   one comparison `ModTwoTopClassComparison e`. The only remaining sphere-side
--   hypotheses are the genuine action input `hα_fixed` (`fbar^*(α) = α`) and the
--   sphere nonvanishing `hne`; all parity reasoning is discharged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L272-L281
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L272-L281

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_ringBridge_of_modTwoTopClassComparison {n : ℕ}
    (e : SphereTopHomologyIso n) (hcmp : ModTwoTopClassComparison e)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (Φ : RPnCohomologyToModelHom n)
    (hα_fixed : (inducedOnRPPullback f hf 1).hom Φ.alpha = Φ.alpha)
    (hne : projPullback n n (cupPowZMod2 Φ.alpha n) ≠ 0) :
    Odd (degreeOfIso e f) := by sorry
