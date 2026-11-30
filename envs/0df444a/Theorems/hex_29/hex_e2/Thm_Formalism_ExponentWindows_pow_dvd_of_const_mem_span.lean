-- Prove2me | Theorems.hex_29.hex_e2.Thm_Formalism_ExponentWindows_pow_dvd_of_const_mem_span
-- name    : Formalism.ExponentWindows.pow_dvd_of_const_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:11:03.335907+00:00
-- url     : https://prove2.me/theorems/29e2fd40-77e9-4ff9-82db-f726d20ae81c
-- title:
--   Exponent Windows: pow dvd of const mem span
-- statement:
--   The Exponent Windows construction uses the pow dvd of const mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GroundTheory.lean#L92-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GroundTheory.lean#L92-L125

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries

theorem Formalism.ExponentWindows.pow_dvd_of_const_mem_span : ConstDist := by sorry
