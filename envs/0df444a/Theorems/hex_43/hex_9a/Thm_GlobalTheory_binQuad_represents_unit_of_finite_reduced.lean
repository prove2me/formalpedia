-- Prove2me | Theorems.hex_43.hex_9a.Thm_GlobalTheory_binQuad_represents_unit_of_finite_reduced
-- name    : GlobalTheory.binQuad_represents_unit_of_finite_reduced
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:05.828862+00:00
-- url     : https://prove2.me/theorems/439ab130-8454-4290-9650-8ae79756e88b
-- title:
--   Global Theory: bin Quad represents unit of finite reduced
-- statement:
--   The Global Theory construction uses the bin Quad represents unit of finite reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BinQuadRepresentsUnitOfFiniteReduced.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BinQuadRepresentsUnitOfFiniteReduced.lean#L8-L17

import Mathlib
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldCase
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BinQuadRepresentsUnitOfFiniteReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.binQuad_represents_unit_of_finite_reduced (S : Type) [CommRing S] [Finite S]
    [IsReduced S] (t m f : S) (hd : IsUnit (t ^ 2 - 4 * m)) (hf : IsUnit f) :
    ∃ a b : S, a ^ 2 + t * a * b + m * b ^ 2 = f := by sorry
