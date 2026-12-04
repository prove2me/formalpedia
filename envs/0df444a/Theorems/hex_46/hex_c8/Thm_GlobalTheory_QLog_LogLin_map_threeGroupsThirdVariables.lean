-- Prove2me | Theorems.hex_46.hex_c8.Thm_GlobalTheory_QLog_LogLin_map_threeGroupsThirdVariables
-- name    : GlobalTheory.QLog.LogLin.map_threeGroupsThirdVariables
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:04:57.049498+00:00
-- url     : https://prove2.me/theorems/46c8939e-b7cd-5f16-ade9-ae91f8ee3927
-- title:
--   Log Lin: map three Groups Third Variables
-- statement:
--   The Log Lin construction uses the map three Groups Third Variables property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalGroupLawLogWithLinearPart.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalGroupLawLogWithLinearPart.lean#L37-L38

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_fe.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPart
import Theorems.hex_4a.hex_5d.Thm_GlobalTheory_CobSymCoc_map_threeGroupsThirdVariables
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LogLin
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

theorem GlobalTheory.QLog.LogLin.map_threeGroupsThirdVariables (h : R →+* S) : (fun i => map h (x3 (R := R) (d := d) i)) = x3 := by sorry
