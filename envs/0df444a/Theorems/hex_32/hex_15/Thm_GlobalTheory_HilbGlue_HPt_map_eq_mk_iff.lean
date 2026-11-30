-- Prove2me | Theorems.hex_32.hex_15.Thm_GlobalTheory_HilbGlue_HPt_map_eq_mk_iff
-- name    : GlobalTheory.HilbGlue.HPt.map_eq_mk_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:06:54.612936+00:00
-- url     : https://prove2.me/theorems/3215a7ec-72a5-5911-9a65-81046b3207cb
-- title:
--   HPt: map eq mk iff
-- statement:
--   The HPt construction uses the map eq mk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapEqKerIff.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapEqKerIff.lean#L80-L85

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HilbGlue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
variable {S Z : Scheme.{0}} (z : Z ⟶ S)
variable (r : ℕ)
variable {z r}

theorem GlobalTheory.HilbGlue.HPt.map_eq_mk_iff {T T' : Scheme.{0}} (c : T' ⟶ T) (x : HPt z r T) {k : T' ⟶ S}
    (w : c ≫ x.1 = k) (J : HIdeal z r k) :
    HPt.map c x = ⟨k, J⟩ ↔ x.2.1.comap (bc z c x.1 k w) = J.1 := by sorry
