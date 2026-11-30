-- Prove2me | Theorems.hex_0e.hex_e0.Thm_Formalism_BasicNotions_f_le_m_sq_n
-- name    : Formalism.BasicNotions.f_le_m_sq_n
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:35:01.103273+00:00
-- url     : https://prove2.me/theorems/0ee0fb24-e661-58e0-a19d-41093bb3ba21
-- title:
--   Basic Notions: f le m sq n
-- statement:
--   The Basic Notions construction uses the f le m sq n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams.lean#L316-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams.lean#L316-L320

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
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
open NumberField
open LevelStarExponents

theorem Formalism.BasicNotions.f_le_m_sq_n (R : Ranks) : R.f ≤ R.m ^ 2 * R.n := by sorry
