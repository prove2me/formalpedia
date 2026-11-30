-- Prove2me | Theorems.hex_42.hex_b7.Thm_GlobalTheory_T_heckeSumAtCuspHahn_coeff_of_integral_exponents
-- name    : GlobalTheory.T.heckeSumAtCuspHahn_coeff_of_integral_exponents
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:26:21.816749+00:00
-- url     : https://prove2.me/theorems/42b7b626-70d9-4bbf-8c3d-03639e25840c
-- title:
--   T: hecke Sum At Cusp Hahn coeff of integral exponents
-- statement:
--   The T construction uses the hecke Sum At Cusp Hahn coeff of integral exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponentsStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponentsStatement.lean#L6-L8

import Mathlib
import Definitions.hex_f1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumAtCuspHahnCoeffOfIntegralExponents
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumAtCuspHahnCoeffOfIntegralExponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeSumAtCuspHahn_coeff_of_integral_exponents : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (q : ℕ), 0 < q → ∀ φ : HahnSeries ℚ Ω,
  (∀ r : ℚ, φ.coeff r ≠ 0 → r.den = 1) → ∀ s : ℚ, (hq ε q φ).coeff s = if s.den = 1 then φ.coeff ((q : ℚ) * s) else 0 := by sorry
