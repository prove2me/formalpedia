-- Prove2me | Theorems.hex_44.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_lt_3f3cad332a2c
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_lt_3f3cad332a2c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:39.53668+00:00
-- url     : https://prove2.me/theorems/446dff47-d806-451f-90c1-2165600200d2
-- title:
--   P2 M Formalism Basic Notions Examples  Ur norm aeval lt 3f3cad332a2c: P2 M Formalism Basic Notions Examples  Ur norm aeval lt 3f3cad332a2c
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur norm aeval lt 3f3cad332a2c construction uses the P2 M Formalism Basic Notions Examples  Ur norm aeval lt 3f3cad332a2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L92-L102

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_lt_3f3cad332a2c (g : (ball M)[X]) (h : g.map (residue (ball M)) = 0) {α : C} (hα : ‖α‖ ≤ 1) :
    ‖aeval α g‖ < 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«norm_aeval_lt» := P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_lt_3f3cad332a2c
