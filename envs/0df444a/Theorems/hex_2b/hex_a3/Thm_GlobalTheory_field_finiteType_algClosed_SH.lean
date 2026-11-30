-- Prove2me | Theorems.hex_2b.hex_a3.Thm_GlobalTheory_field_finiteType_algClosed_SH
-- name    : GlobalTheory.field_finiteType_algClosed_SH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:25.859988+00:00
-- url     : https://prove2.me/theorems/2ba36df0-3ec1-5dda-b7b9-c6505049466b
-- title:
--   Global Theory: field finite Type alg Closed SH
-- statement:
--   The Global Theory construction uses the field finite Type alg Closed SH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFieldStrictlyHenselian.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFieldStrictlyHenselian.lean#L7-L20

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFieldStrictlyHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.field_finiteType_algClosed_SH : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B], IsField B → SH B := by sorry
