-- Prove2me | Theorems.hex_38.hex_29.Thm_P2M_Formalism_BasicNotions_Examples__Ur_max_eq_3d9af3868f7f
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_max_eq_3d9af3868f7f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:44.621089+00:00
-- url     : https://prove2.me/theorems/38295383-fe47-49f5-9caa-7b0f7581ab07
-- title:
--   P2 M Formalism Basic Notions Examples  Ur max eq 3d9af3868f7f: P2 M Formalism Basic Notions Examples  Ur max eq 3d9af3868f7f
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur max eq 3d9af3868f7f construction uses the P2 M Formalism Basic Notions Examples  Ur max eq 3d9af3868f7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L115-L125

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
include h0 hD

theorem P2M_Formalism_BasicNotions_Examples__Ur_max_eq_3d9af3868f7f : maximalIdeal (ball M) = Ideal.span {(⟨π, hπ, h1.le⟩ : ball M)} := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«max_eq» := P2M_Formalism_BasicNotions_Examples__Ur_max_eq_3d9af3868f7f
