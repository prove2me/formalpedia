-- Prove2me | Theorems.hex_02.hex_a7.Thm_P2M_Formalism_BasicNotions_Examples__Ur_exists_max_6d391951872d
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_exists_max_6d391951872d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:26.527817+00:00
-- url     : https://prove2.me/theorems/02a703c5-3a96-4f9c-91fb-c6c6a135d904
-- title:
--   P2 M Formalism Basic Notions Examples  Ur exists max 6d391951872d: P2 M Formalism Basic Notions Examples  Ur exists max 6d391951872d
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur exists max 6d391951872d construction uses the P2 M Formalism Basic Notions Examples  Ur exists max 6d391951872d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L163-L168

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_exists_max_6d391951872d (L : Subfield C) (π : C) (hL : Disc L π) :
    ∃ M, L ≤ M ∧ Maximal (fun M => Disc M π) M := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«exists_max» := P2M_Formalism_BasicNotions_Examples__Ur_exists_max_6d391951872d
