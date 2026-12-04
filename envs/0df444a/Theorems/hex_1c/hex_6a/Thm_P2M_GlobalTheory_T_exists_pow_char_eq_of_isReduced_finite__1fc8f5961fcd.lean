-- Prove2me | Theorems.hex_1c.hex_6a.Thm_P2M_GlobalTheory_T_exists_pow_char_eq_of_isReduced_finite__1fc8f5961fcd
-- name    : P2M_GlobalTheory_T_exists_pow_char_eq_of_isReduced_finite__1fc8f5961fcd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:44:48.84426+00:00
-- url     : https://prove2.me/theorems/1c6a0c30-a884-5984-b62a-61480bcea58f
-- title:
--   P2 M Global Theory T exists pow char eq of is Reduced finite  1fc8f5961fcd: P2 M Global Theory T exists pow char eq of is Reduced finite  1fc8f5961fcd
-- statement:
--   The P2 M Global Theory T exists pow char eq of is Reduced finite  1fc8f5961fcd construction uses the P2 M Global Theory T exists pow char eq of is Reduced finite  1fc8f5961fcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowCharEqOfIsReducedFiniteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowCharEqOfIsReducedFiniteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFinite
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_pow_char_eq_of_isReduced_finite__1fc8f5961fcd : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A], ∀ a : A, ∃ b : A, a = b ^ p := by sorry

alias «GlobalTheory».«T».«exists_pow_char_eq_of_isReduced_finite'» := P2M_GlobalTheory_T_exists_pow_char_eq_of_isReduced_finite__1fc8f5961fcd
