-- Prove2me | Theorems.hex_38.hex_7a.Thm_GlobalTheory_T_exists_indefiniteUnitary_boost_hilbertSchmidt
-- name    : GlobalTheory.T.exists_indefiniteUnitary_boost_hilbertSchmidt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:29:45.702749+00:00
-- url     : https://prove2.me/theorems/387a4f89-8083-5963-8d2f-b6d471f76916
-- title:
--   T: exists indefinite Unitary boost hilbert Schmidt
-- statement:
--   The T construction uses the exists indefinite Unitary boost hilbert Schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidt
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL GlobalTheory.SepReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_indefiniteUnitary_boost_hilbertSchmidt : ∀ (m : ℕ) (ε : Fin m → Bool) (a b : Fin m → ℂ), (∀ i, ε i = false → a i = 0) → (∀ i, ε i = true → b i = 0) → ∑ i, ‖a i‖ ^ 2 = 1 + ∑ i, ‖b i‖ ^ 2 → ∃ A ∈ UJset ε, (∀ i, ∑ j, A i j * a j = (Real.sqrt (∑ j, ‖a j‖ ^ 2) : ℂ) * (a i + b i)) ∧ hsn A ^ 2 ≤ (m : ℝ) + 2 * ∑ i, ‖a i + b i‖ ^ 2 := by sorry
