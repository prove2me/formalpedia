-- Prove2me | solution 1 for GlobalTheory.TwistGoodCompare.atPlace_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:36:10.208055+00:00
-- url     : https://prove2.me/submissions/a7148e6a-2c46-40a4-9820-5bcf7d595788

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
import Theorems.hex_4d.hex_13.Thm_GlobalTheory_TwistGoodCompare_liesUnder_of_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems (TwDatum Twisted SameBelow SamePair LiesUnder TwistedPlaceSettings namedPrimes expDat GoodDatum GoodSystem
  recorded ExistsChoice WithToricIntegralityConstant FamTwGood TwGoodClosed)
open GlobalTheory GlobalTheory.TwistGoodCompare
variable {D : D7}
namespace GlobalTheory.TwistGoodCompare
theorem _root_.solution (hG : IsGalois ℚ ↥D.LL0) {c : NChoice D} (h : NChTie D c) : AtPlace (recorded c) := by
  intro w _
  have := liesUnder_of_tie hG h w
  split_ifs at this
  exacts [Or.inl this, Or.inr this]
end GlobalTheory.TwistGoodCompare
