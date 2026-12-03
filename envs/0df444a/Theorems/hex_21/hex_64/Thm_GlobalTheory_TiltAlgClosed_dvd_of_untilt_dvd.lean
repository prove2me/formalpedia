-- Prove2me | Theorems.hex_21.hex_64.Thm_GlobalTheory_TiltAlgClosed_dvd_of_untilt_dvd
-- name    : GlobalTheory.TiltAlgClosed.dvd_of_untilt_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:21:45.531328+00:00
-- url     : https://prove2.me/theorems/2164bf4b-821e-41ca-a7b3-d9ec14cd371f
-- title:
--   Tilt Alg Closed: dvd of untilt dvd
-- statement:
--   The Tilt Alg Closed construction uses the dvd of untilt dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L201-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L201-L234

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.TiltAlgClosed.dvd_of_untilt_dvd {x y : PreTilt O p} (h : x.untilt ∣ y.untilt) : x ∣ y := by sorry
