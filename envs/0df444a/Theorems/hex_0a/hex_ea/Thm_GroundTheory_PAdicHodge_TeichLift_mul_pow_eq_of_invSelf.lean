-- Prove2me | Theorems.hex_0a.hex_ea.Thm_GroundTheory_PAdicHodge_TeichLift_mul_pow_eq_of_invSelf
-- name    : GroundTheory.PAdicHodge.TeichLift.mul_pow_eq_of_invSelf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:25.739188+00:00
-- url     : https://prove2.me/theorems/0aea26d6-93f6-4233-8a14-c2b7d22ea03e
-- title:
--   Teich Lift: mul pow eq of inv Self
-- statement:
--   The Teich Lift construction uses the mul pow eq of inv Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L79-L82

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.mul_pow_eq_of_invSelf {x : Γ} (N : ℕ) :
    (algebraMap Γ T.B x * IsLocalization.Away.invSelf T.π ^ N) * algebraMap Γ T.B T.π ^ N =
      algebraMap Γ T.B x := by sorry
