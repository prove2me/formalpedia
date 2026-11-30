-- Prove2me | Theorems.hex_27.hex_65.Thm_GlobalTheory_commonDenom_finset
-- name    : GlobalTheory.commonDenom_finset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:34.983868+00:00
-- url     : https://prove2.me/theorems/27657830-53d1-4b9f-b42f-8e74abe817c0
-- title:
--   Global Theory: common Denom finset
-- statement:
--   The Global Theory construction uses the common Denom finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementCoordinatePolynomials.lean#L6-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementCoordinatePolynomials.lean#L6-L33

import Mathlib
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomials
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

theorem GlobalTheory.commonDenom_finset {k C : Type} [Field k] [Field C] [Algebra k C] {d : ℕ}
    (t : Fin d → C) (F : Finset C)
    (hF : ∀ y ∈ F, y ∈ IntermediateField.adjoin k (Set.range t)) :
    ∃ Δ : MvPolynomial (Fin d) k, MvPolynomial.aeval t Δ ≠ 0 ∧
      ∀ y ∈ F, ∃ r : MvPolynomial (Fin d) k, MvPolynomial.aeval t r = MvPolynomial.aeval t Δ * y := by sorry
