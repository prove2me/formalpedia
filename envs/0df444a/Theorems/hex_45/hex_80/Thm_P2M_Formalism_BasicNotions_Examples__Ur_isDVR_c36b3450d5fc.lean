-- Prove2me | Theorems.hex_45.hex_80.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:58.050831+00:00
-- url     : https://prove2.me/theorems/4580130c-d76e-4428-9d9d-25447b57a90b
-- title:
--   P2 M Formalism Basic Notions Examples  Ur is DVR c36b3450d5fc: P2 M Formalism Basic Notions Examples  Ur is DVR c36b3450d5fc
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur is DVR c36b3450d5fc construction uses the P2 M Formalism Basic Notions Examples  Ur is DVR c36b3450d5fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L128-L137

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
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
include hπ h0 h1 hD

theorem P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc : IsDiscreteValuationRing (ball M) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«isDVR» := P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc
