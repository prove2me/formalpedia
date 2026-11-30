-- Prove2me | Theorems.hex_19.hex_e6.Thm_GlobalTheory_T_re_antidiagonal_entry_eq_zero_of_flagDepth
-- name    : GlobalTheory.T.re_antidiagonal_entry_eq_zero_of_flagDepth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:49.621958+00:00
-- url     : https://prove2.me/theorems/19e6c5d5-7355-5bcc-ae18-0412f6ef2b24
-- title:
--   T: re antidiagonal entry eq zero of flag Depth
-- statement:
--   The T construction uses the re antidiagonal entry eq zero of flag Depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ReAntidiagonalEntryEqZeroOfFlagDepthStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ReAntidiagonalEntryEqZeroOfFlagDepthStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReAntidiagonalEntryEqZeroOfFlagDepth
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_eb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReAntidiagonalEntryEqZeroOfFlagDepthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.re_antidiagonal_entry_eq_zero_of_flagDepth : ∀ (k r : ℕ) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (a : Fin r), x ∈ Nset k r → Dep k r (2 * r - 2 * a.val) (x - 1) → (x (eI k r a) (esI k r a)).re = 0 := by sorry
