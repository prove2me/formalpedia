-- Prove2me | solution 1 for GlobalTheory.orderOf_moving_stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:14:29.151266+00:00
-- url     : https://prove2.me/submissions/07d2be39-2502-4d69-8e38-899c7f81a822

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_79.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicit
import Theorems.hex_83.hex_a3.Thm_GlobalTheory_orderOf_moving
import Theorems.hex_32.hex_f0.Thm_UpperTheory_KStar_Words_orderOf_moving


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {fr : Formalism.HC.Frame} (φ : fr.GG), φ.1.2 = -1 → orderOf φ = Nat.lcm 2 (orderOf φ.2) :=
  fun {fr} φ h => orderOf_moving fr φ h
end GlobalTheory
