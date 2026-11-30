-- Prove2me | Theorems.hex_1f.hex_0b.Thm_P2M_Formalism_BasicNotions_Examples__order_gPsi_e34481e51390
-- name    : P2M_Formalism_BasicNotions_Examples__order_gPsi_e34481e51390
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:59:49.312804+00:00
-- url     : https://prove2.me/theorems/1f0b7a56-f96a-562b-b5e1-e3496cffa5c5
-- title:
--   P2 M Formalism Basic Notions Examples  order g Psi e34481e51390: P2 M Formalism Basic Notions Examples  order g Psi e34481e51390
-- statement:
--   The P2 M Formalism Basic Notions Examples  order g Psi e34481e51390 construction uses the P2 M Formalism Basic Notions Examples  order g Psi e34481e51390 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L49-L50

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}

theorem P2M_Formalism_BasicNotions_Examples__order_gPsi_e34481e51390 (S : Served D.host p) : orderOf (gPsi S) = addOrderOf (hP D p) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«order_gPsi» := P2M_Formalism_BasicNotions_Examples__order_gPsi_e34481e51390
