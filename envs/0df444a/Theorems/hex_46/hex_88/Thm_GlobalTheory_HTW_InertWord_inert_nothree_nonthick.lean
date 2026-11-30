-- Prove2me | Theorems.hex_46.hex_88.Thm_GlobalTheory_HTW_InertWord_inert_nothree_nonthick
-- name    : GlobalTheory.HTW.InertWord.inert_nothree_nonthick
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:08.794789+00:00
-- url     : https://prove2.me/theorems/4688b590-4c81-5242-aaca-6411636fa0ec
-- title:
--   Inert Word: inert nothree nonthick
-- statement:
--   The Inert Word construction uses the inert nothree nonthick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNonthickLetterNoThreeThick.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNonthickLetterNoThreeThick.lean#L16-L46

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_7e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexConjugationOrbitOneRealPlaceStatement
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostTwoThickInWindowLongOrbitStatement
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostOneStatement
import Definitions.hex_ce.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicitStatement
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbitStatement
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindowStatement
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.InertWord

theorem GlobalTheory.HTW.InertWord.inert_nothree_nonthick : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), 3 ≤ H.Lw → φ.1.2 = -1 →
    ¬ (φ = R.cc ∧ Thick H τ) →
    NoThree (fun i : ZMod (orderOf φ) => Thick H (letter τ φ i)) ∧
      ∃ i : ZMod (orderOf φ), ¬ Thick H (letter τ φ i) := by sorry
