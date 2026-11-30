-- Prove2me | Theorems.hex_03.hex_dd.Thm_GlobalTheory_T_cloudLowJumps_reflect_and_card
-- name    : GlobalTheory.T.cloudLowJumps_reflect_and_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:18.163088+00:00
-- url     : https://prove2.me/theorems/03dd0461-641a-5b70-a989-f0bdedfb0951
-- title:
--   T: cloud Low Jumps reflect and card
-- statement:
--   The T construction uses the cloud Low Jumps reflect and card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CloudLowJumpsReflectAndCardStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CloudLowJumpsReflectAndCardStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CloudLowJumpsReflectAndCard
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CloudLowJumpsReflectAndCardStatement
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

theorem GlobalTheory.T.cloudLowJumps_reflect_and_card : ∀ {R : Ranks} (P : HCParam R) (j : Fin R.m), jR P j false = (jR P j true).map (fun u => (R.t : ℤ) - 1 - u) ∧ ∀ s, (jW P j s).card = R.r ∧ (jR P j s).card = R.nV ∧ (jT2 P j s).card = R.r ∧ jT2 P j s ≤ jT1 P j s := by sorry
