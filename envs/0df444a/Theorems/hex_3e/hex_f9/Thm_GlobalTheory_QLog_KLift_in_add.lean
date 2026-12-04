-- Prove2me | Theorems.hex_3e.hex_f9.Thm_GlobalTheory_QLog_KLift_in_add
-- name    : GlobalTheory.QLog.KLift.in_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:17.290152+00:00
-- url     : https://prove2.me/theorems/3ef9f87c-3a31-5429-a12a-a2c10eb555c1
-- title:
--   KLift: in add
-- statement:
--   The KLift construction uses the in add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftQuasiLogarithmAlongPdThickening.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftQuasiLogarithmAlongPdThickening.lean#L114-L118

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_QLogDiff_in_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}

theorem GlobalTheory.QLog.KLift.in_add {N : Ideal B} {f g : MvPowerSeries σ Q} (hf : In N f) (hg : In N g) : In N (f + g) := by sorry
