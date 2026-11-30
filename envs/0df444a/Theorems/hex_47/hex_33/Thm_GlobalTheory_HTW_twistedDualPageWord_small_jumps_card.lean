-- Prove2me | Theorems.hex_47.hex_33.Thm_GlobalTheory_HTW_twistedDualPageWord_small_jumps_card
-- name    : GlobalTheory.HTW.twistedDualPageWord_small_jumps_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:56:48.135475+00:00
-- url     : https://prove2.me/theorems/473316de-2d01-50a9-94dc-4e09b2fe3af2
-- title:
--   HTW: twisted Dual Page Word small jumps card
-- statement:
--   The HTW construction uses the twisted Dual Page Word small jumps card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordSmallJumpsCard.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordSmallJumpsCard.lean#L13-L28

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CloudLowJumpsReflectAndCardStatement
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRankStatement
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordSmallJumpsCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.twistedDualPageWord_small_jumps_card : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → (pageWord L j ε τ φ).T2 ∧ ∀ i, ((pageWord L j ε τ φ).J2 i).card = D.R.r ∧ (((pageWord L j ε τ φ).J2 i).filter fun u : ℤ => |u| ≤ (etaHat L : ℤ)).card = D.R.m := by sorry
