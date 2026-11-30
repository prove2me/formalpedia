-- Prove2me | Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
-- name    : Formalism.BasicNotions.posPl_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:49.934003+00:00
-- url     : https://prove2.me/theorems/3c9da9b2-ca12-4539-ade4-f1d1e539b594
-- title:
--   Basic Notions: pos Pl add
-- statement:
--   The Basic Notions construction uses the pos Pl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L28-L44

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

theorem Formalism.BasicNotions.posPl_add (D : D7) (p : ℕ) (z : Bool × HH D) (a b : ℕ) :
    posPl D p (posPl D p z a) b = posPl D p z (a + b) := by sorry
