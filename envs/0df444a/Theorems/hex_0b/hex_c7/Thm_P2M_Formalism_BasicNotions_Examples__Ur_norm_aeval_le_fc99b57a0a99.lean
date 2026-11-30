-- Prove2me | Theorems.hex_0b.hex_c7.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_le_fc99b57a0a99
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_le_fc99b57a0a99
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:49.420909+00:00
-- url     : https://prove2.me/theorems/0bc77b3d-d684-4743-b90b-9c2fd5b27549
-- title:
--   P2 M Formalism Basic Notions Examples  Ur norm aeval le fc99b57a0a99: P2 M Formalism Basic Notions Examples  Ur norm aeval le fc99b57a0a99
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur norm aeval le fc99b57a0a99 construction uses the P2 M Formalism Basic Notions Examples  Ur norm aeval le fc99b57a0a99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L104-L108

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)

theorem P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_le_fc99b57a0a99 (g : (ball M)[X]) {α : C} (hα : ‖α‖ ≤ 1) : ‖aeval α g‖ ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«norm_aeval_le» := P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_le_fc99b57a0a99
