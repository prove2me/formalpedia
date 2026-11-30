-- Prove2me | Theorems.hex_04.hex_84.Thm_Formalism_BasicNotions_positionPlace_conjugate_partner
-- name    : Formalism.BasicNotions.positionPlace_conjugate_partner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:32:15.81133+00:00
-- url     : https://prove2.me/theorems/0484313d-949a-47e1-93d9-18ed1a67e90d
-- title:
--   Basic Notions: position Place conjugate partner
-- statement:
--   The Basic Notions construction uses the position Place conjugate partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L22-L23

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

theorem Formalism.BasicNotions.positionPlace_conjugate_partner (D : D7) (p : ℕ) (t : HH D) (e : ℕ) : posPl D p (false, t) e = partner D p t e := by sorry
