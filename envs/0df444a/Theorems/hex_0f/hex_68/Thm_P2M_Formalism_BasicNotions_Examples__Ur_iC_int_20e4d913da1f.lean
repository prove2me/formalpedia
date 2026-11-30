-- Prove2me | Theorems.hex_0f.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:59.639789+00:00
-- url     : https://prove2.me/theorems/0f68b4a8-acd3-4a1e-ae52-5aeb3ab1fad4
-- title:
--   P2 M Formalism Basic Notions Examples  Ur i C int 20e4d913da1f: P2 M Formalism Basic Notions Examples  Ur i C int 20e4d913da1f
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur i C int 20e4d913da1f construction uses the P2 M Formalism Basic Notions Examples  Ur i C int 20e4d913da1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L74-L77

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f (x : FractionRing (ball M)) :
    ‖iC M x‖ ≤ 1 ↔ x ∈ (algebraMap (ball M) (FractionRing (ball M))).range := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«iC_int» := P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f
