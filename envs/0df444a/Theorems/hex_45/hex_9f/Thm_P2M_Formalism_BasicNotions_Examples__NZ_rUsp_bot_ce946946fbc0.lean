-- Prove2me | Theorems.hex_45.hex_9f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rUsp_bot_ce946946fbc0
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rUsp_bot_ce946946fbc0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:43.341567+00:00
-- url     : https://prove2.me/theorems/459f1c52-7036-5594-933a-cb5aed86b686
-- title:
--   P2 M Formalism Basic Notions Examples  NZ r Usp bot ce946946fbc0: P2 M Formalism Basic Notions Examples  NZ r Usp bot ce946946fbc0
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ r Usp bot ce946946fbc0 construction uses the P2 M Formalism Basic Notions Examples  NZ r Usp bot ce946946fbc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L161-L162

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} (D : Rows.Data R)

theorem P2M_Formalism_BasicNotions_Examples__NZ_rUsp_bot_ce946946fbc0 {μ} (he : D.eOp μ = LinearMap.id) (hi : Function.Injective (D.iota μ)) : D.Usp μ = ⊥ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rUsp_bot» := P2M_Formalism_BasicNotions_Examples__NZ_rUsp_bot_ce946946fbc0
