-- Prove2me | Theorems.hex_3d.hex_61.Thm_P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:51.844436+00:00
-- url     : https://prove2.me/theorems/3d61c9ec-3b26-4ee7-8263-34bfa7395e75
-- title:
--   P2 M Formalism Basic Notions Examples  Ur lifts of coeff f3d752f1dd10: P2 M Formalism Basic Notions Examples  Ur lifts of coeff f3d752f1dd10
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur lifts of coeff f3d752f1dd10 construction uses the P2 M Formalism Basic Notions Examples  Ur lifts of coeff f3d752f1dd10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L89-L90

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10 (g : M[X]) (h : ∀ n, ‖(g.coeff n : C)‖ ≤ 1) : g ∈ lifts (algebraMap (ball M) M) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«lifts_of_coeff» := P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10
