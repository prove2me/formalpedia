-- Prove2me | Theorems.hex_41.hex_06.Thm_GlobalTheory_T_small_constant_term_cone
-- name    : GlobalTheory.T.small_constant_term_cone
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:45:59.881161+00:00
-- url     : https://prove2.me/theorems/41068f61-60d5-5a73-b494-02d42848657c
-- title:
--   T: small constant term cone
-- statement:
--   The T construction uses the small constant term cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallConstantTermConeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallConstantTermConeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermCone
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_46.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.small_constant_term_cone : GlobalTheory.ThK.KP → GlobalTheory.ThK.CTSmallCone := by sorry
