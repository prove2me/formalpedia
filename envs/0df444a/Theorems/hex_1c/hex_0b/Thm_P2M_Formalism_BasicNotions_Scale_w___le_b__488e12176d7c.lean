-- Prove2me | Theorems.hex_1c.hex_0b.Thm_P2M_Formalism_BasicNotions_Scale_w___le_b__488e12176d7c
-- name    : P2M_Formalism_BasicNotions_Scale_w___le_b__488e12176d7c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:42:52.613705+00:00
-- url     : https://prove2.me/theorems/1c0b2870-c0b9-488e-bc68-164f5da3aacc
-- title:
--   P2 M Formalism Basic Notions Scale w   le b  488e12176d7c: P2 M Formalism Basic Notions Scale w   le b  488e12176d7c
-- statement:
--   The P2 M Formalism Basic Notions Scale w   le b  488e12176d7c construction uses the P2 M Formalism Basic Notions Scale w   le b  488e12176d7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L25-L28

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

theorem P2M_Formalism_BasicNotions_Scale_w___le_b__488e12176d7c (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.b' := by sorry

alias «Formalism».«BasicNotions».«Scale».«w''_le_b'» := P2M_Formalism_BasicNotions_Scale_w___le_b__488e12176d7c
