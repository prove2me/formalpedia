-- Prove2me | Theorems.hex_3f.hex_ec.Thm_Formalism_BasicNotions_posPl_period
-- name    : Formalism.BasicNotions.posPl_period
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:32:35.147556+00:00
-- url     : https://prove2.me/theorems/3fec5057-2ac6-4c7b-9747-0e852fc3559b
-- title:
--   Basic Notions: pos Pl period
-- statement:
--   The Basic Notions construction uses the pos Pl period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L53-L68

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

theorem Formalism.BasicNotions.posPl_period (D : D7) (p : ℕ) (z : Bool × HH D) : posPl D p z (nP D p) = z := by sorry
