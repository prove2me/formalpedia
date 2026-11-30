-- Prove2me | Theorems.hex_35.hex_d8.Thm_Formalism_BasicNotions_posPl_zero
-- name    : Formalism.BasicNotions.posPl_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:32.201305+00:00
-- url     : https://prove2.me/theorems/35d8bb24-1542-4e19-99a6-f28ca2cf295c
-- title:
--   Basic Notions: pos Pl zero
-- statement:
--   The Basic Notions construction uses the pos Pl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L25-L26

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators

theorem Formalism.BasicNotions.posPl_zero (D : D7) (p : ℕ) (z : Bool × HH D) : posPl D p z 0 = z := by sorry
