-- Prove2me | Theorems.hex_48.hex_83.Thm_P2M_GlobalTheory_CayleyUnit_cT_smul___05559f981ef5
-- name    : P2M_GlobalTheory_CayleyUnit_cT_smul___05559f981ef5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:55.815481+00:00
-- url     : https://prove2.me/theorems/48834fe2-7ac7-56d7-a0d5-bea8bfb3ae88
-- title:
--   P2 M Global Theory Cayley Unit c T smul   05559f981ef5: P2 M Global Theory Cayley Unit c T smul   05559f981ef5
-- statement:
--   The P2 M Global Theory Cayley Unit c T smul   05559f981ef5 construction uses the P2 M Global Theory Cayley Unit c T smul   05559f981ef5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean#L25-L27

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

theorem P2M_GlobalTheory_CayleyUnit_cT_smul___05559f981ef5 (τ : R →+* R) (c : R) (A : Matrix n n R) :
    Formalism.UG.cT τ (c • A) = τ c • Formalism.UG.cT τ A := by sorry

alias «GlobalTheory».«CayleyUnit».«cT_smul''» := P2M_GlobalTheory_CayleyUnit_cT_smul___05559f981ef5
