-- Prove2me | solution 1 for GlobalTheory.T.abelianSchemeSquareZeroLifts_of_hodgeDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:34:49.589207+00:00
-- url     : https://prove2.me/submissions/76db9cee-a832-4c93-9ba4-13ce2c094868

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSquareZeroLiftsOfHodgeDeRham
import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_ac.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSquareZeroLiftsOfHodgeDeRhamStatement
import Theorems.hex_37.hex_96.Thm_GlobalTheory_LiftSys_abelianSchemeLifts_of_hodgeDeRham


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CrystallineSmoothLift → AbelianHodgeDeRham → AbelianSchemeLifts := by
  first | exact @GlobalTheory.LiftSys.abelianSchemeLifts_of_hodgeDeRham | exact GlobalTheory.LiftSys.abelianSchemeLifts_of_hodgeDeRham | (intros; apply GlobalTheory.LiftSys.abelianSchemeLifts_of_hodgeDeRham <;> assumption)
end _root_.GlobalTheory.T
