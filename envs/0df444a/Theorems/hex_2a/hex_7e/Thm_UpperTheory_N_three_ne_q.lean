-- Prove2me | Theorems.hex_2a.hex_7e.Thm_UpperTheory_N_three_ne_q
-- name    : UpperTheory.N.three_ne_q
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:30.027112+00:00
-- url     : https://prove2.me/theorems/2a7eec6d-ff00-5135-a961-2512aa701476
-- title:
--   N: three ne q
-- statement:
--   The N construction uses the three ne q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ThreeHost.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ThreeHost.lean#L8-L11

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d7.hex_54.Def_Development_AutomorphicArithmetic_ResidueCharacters_ThreeHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N

theorem UpperTheory.N.three_ne_q (D : D7) : 3 ≠ D.host.q ∧ 3 ≠ D.host.d := by sorry
