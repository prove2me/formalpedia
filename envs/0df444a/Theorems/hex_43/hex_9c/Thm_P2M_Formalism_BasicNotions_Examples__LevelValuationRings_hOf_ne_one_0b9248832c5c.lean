-- Prove2me | Theorems.hex_43.hex_9c.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hOf_ne_one_0b9248832c5c
-- name    : P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hOf_ne_one_0b9248832c5c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:57:10.839049+00:00
-- url     : https://prove2.me/theorems/439cfdda-a5d6-408c-8552-f8597afda2b1
-- title:
--   P2 M Formalism Basic Notions Examples  Level Valuation Rings h Of ne one 0b9248832c5c: P2 M Formalism Basic Notions Examples  Level Valuation Rings h Of ne one 0b9248832c5c
-- statement:
--   The P2 M Formalism Basic Notions Examples  Level Valuation Rings h Of ne one 0b9248832c5c construction uses the P2 M Formalism Basic Notions Examples  Level Valuation Rings h Of ne one 0b9248832c5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L178-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L178-L183

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {R : Ranks} (H : Host R) (p : ℕ)

theorem P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hOf_ne_one_0b9248832c5c (hp : p.Prime) (hc : H.cls p = .inertClass) (hn : HNeZero H p) :
    hOf H p ≠ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LevelValuationRings».«hOf_ne_one» := P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hOf_ne_one_0b9248832c5c
