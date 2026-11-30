-- Prove2me | Theorems.hex_2a.hex_db.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ball_closed_e192ab931b7e
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_ball_closed_e192ab931b7e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:28:27.284622+00:00
-- url     : https://prove2.me/theorems/2adb907f-f5c7-429d-b573-b3a40d6191ba
-- title:
--   P2 M Formalism Basic Notions Examples  Ur ball closed e192ab931b7e: P2 M Formalism Basic Notions Examples  Ur ball closed e192ab931b7e
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur ball closed e192ab931b7e construction uses the P2 M Formalism Basic Notions Examples  Ur ball closed e192ab931b7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L154-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L154-L155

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_ball_closed_e192ab931b7e (hc : IsClosed (M : Set C)) : IsClosed (ball M : Set C) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«ball_closed» := P2M_Formalism_BasicNotions_Examples__Ur_ball_closed_e192ab931b7e
