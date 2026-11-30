-- Prove2me | Theorems.hex_03.hex_dc.Thm_P2M_GlobalTheory_CayleyUnit_cT_sub___6084541a4493
-- name    : P2M_GlobalTheory_CayleyUnit_cT_sub___6084541a4493
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:08.249804+00:00
-- url     : https://prove2.me/theorems/03dc841f-18fb-5d2e-87e9-49984adac2bf
-- title:
--   P2 M Global Theory Cayley Unit c T sub   6084541a4493: P2 M Global Theory Cayley Unit c T sub   6084541a4493
-- statement:
--   The P2 M Global Theory Cayley Unit c T sub   6084541a4493 construction uses the P2 M Global Theory Cayley Unit c T sub   6084541a4493 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L21-L23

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

theorem P2M_GlobalTheory_CayleyUnit_cT_sub___6084541a4493 (τ : R →+* R) (A B : Matrix n n R) :
    Formalism.UG.cT τ (A - B) = Formalism.UG.cT τ A - Formalism.UG.cT τ B := by sorry

alias «GlobalTheory».«CayleyUnit».«cT_sub''» := P2M_GlobalTheory_CayleyUnit_cT_sub___6084541a4493
