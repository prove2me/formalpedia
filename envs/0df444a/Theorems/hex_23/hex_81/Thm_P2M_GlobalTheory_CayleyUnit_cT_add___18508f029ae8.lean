-- Prove2me | Theorems.hex_23.hex_81.Thm_P2M_GlobalTheory_CayleyUnit_cT_add___18508f029ae8
-- name    : P2M_GlobalTheory_CayleyUnit_cT_add___18508f029ae8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:13.35787+00:00
-- url     : https://prove2.me/theorems/2381fd76-40e4-5f79-a9a8-ba2b23ce7ecc
-- title:
--   P2 M Global Theory Cayley Unit c T add   18508f029ae8: P2 M Global Theory Cayley Unit c T add   18508f029ae8
-- statement:
--   The P2 M Global Theory Cayley Unit c T add   18508f029ae8 construction uses the P2 M Global Theory Cayley Unit c T add   18508f029ae8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L17-L19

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

theorem P2M_GlobalTheory_CayleyUnit_cT_add___18508f029ae8 (τ : R →+* R) (A B : Matrix n n R) :
    Formalism.UG.cT τ (A + B) = Formalism.UG.cT τ A + Formalism.UG.cT τ B := by sorry

alias «GlobalTheory».«CayleyUnit».«cT_add''» := P2M_GlobalTheory_CayleyUnit_cT_add___18508f029ae8
