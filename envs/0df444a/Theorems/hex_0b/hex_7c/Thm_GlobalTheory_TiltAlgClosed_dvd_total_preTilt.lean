-- Prove2me | Theorems.hex_0b.hex_7c.Thm_GlobalTheory_TiltAlgClosed_dvd_total_preTilt
-- name    : GlobalTheory.TiltAlgClosed.dvd_total_preTilt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:40:37.713844+00:00
-- url     : https://prove2.me/theorems/0b7c7ba0-3ada-4611-8faa-d634d382a90d
-- title:
--   Tilt Alg Closed: dvd total pre Tilt
-- statement:
--   The Tilt Alg Closed construction uses the dvd total pre Tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L236-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L236-L237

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

theorem GlobalTheory.TiltAlgClosed.dvd_total_preTilt (x y : PreTilt O p) : x ∣ y ∨ y ∣ x := by sorry
