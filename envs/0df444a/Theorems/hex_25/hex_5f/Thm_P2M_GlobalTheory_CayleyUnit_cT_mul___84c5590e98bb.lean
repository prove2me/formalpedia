-- Prove2me | Theorems.hex_25.hex_5f.Thm_P2M_GlobalTheory_CayleyUnit_cT_mul___84c5590e98bb
-- name    : P2M_GlobalTheory_CayleyUnit_cT_mul___84c5590e98bb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:12.254849+00:00
-- url     : https://prove2.me/theorems/255fd6f7-b571-5cd4-b624-0984b2962c84
-- title:
--   P2 M Global Theory Cayley Unit c T mul   84c5590e98bb: P2 M Global Theory Cayley Unit c T mul   84c5590e98bb
-- statement:
--   The P2 M Global Theory Cayley Unit c T mul   84c5590e98bb construction uses the P2 M Global Theory Cayley Unit c T mul   84c5590e98bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L10-L12

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_63.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CayleyUnit
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_CayleyUnit_cT_mul___84c5590e98bb (τ : R →+* R) (A B : Matrix n n R) :
    Formalism.UG.cT τ (A * B) = Formalism.UG.cT τ B * Formalism.UG.cT τ A := by sorry

alias «GlobalTheory».«CayleyUnit».«cT_mul''» := P2M_GlobalTheory_CayleyUnit_cT_mul___84c5590e98bb
