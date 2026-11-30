-- Prove2me | Theorems.hex_3b.hex_f0.Thm_GlobalTheory_T_inertPrime_nonthick_letter_no_three_thick
-- name    : GlobalTheory.T.inertPrime_nonthick_letter_no_three_thick
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:57:04.876757+00:00
-- url     : https://prove2.me/theorems/3bf05977-8b5a-4a29-9dbe-fa340ec7bb12
-- title:
--   T: inert Prime nonthick letter no three thick
-- statement:
--   The T construction uses the inert Prime nonthick letter no three thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNonthickLetterNoThreeThickStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNonthickLetterNoThreeThickStatement.lean#L8-L9

import Mathlib
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThick
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_44.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThickStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inertPrime_nonthick_letter_no_three_thick : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), 3 ≤ H.Lw → φ.1.2 = -1 → ¬ (φ = R.cc ∧ Thick H τ) → NoThree (fun i : ZMod (orderOf φ) => Thick H (letter τ φ i)) ∧ ∃ i : ZMod (orderOf φ), ¬ Thick H (letter τ φ i) := by sorry
