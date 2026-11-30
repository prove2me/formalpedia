-- Prove2me | Theorems.hex_39.hex_dc.Thm_P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374
-- name    : P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:50:01.616166+00:00
-- url     : https://prove2.me/theorems/39dcc32d-9771-51ae-8018-5056ec7c490d
-- title:
--   P2 M Formalism Basic Notions Scale w   le a 2f8afd085374: P2 M Formalism Basic Notions Scale w   le a 2f8afd085374
-- statement:
--   The P2 M Formalism Basic Notions Scale w   le a 2f8afd085374 construction uses the P2 M Formalism Basic Notions Scale w   le a 2f8afd085374 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L30-L30

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.Scale
variable (s : Scale)

theorem P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374 (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.a := by sorry

alias «Formalism».«BasicNotions».«Scale».«w''_le_a» := P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374
