-- Prove2me | Theorems.hex_3a.hex_2d.Thm_GlobalTheory_T_highestWeight_le_span_sup_fockCoinvariants
-- name    : GlobalTheory.T.highestWeight_le_span_sup_fockCoinvariants
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:55:42.615138+00:00
-- url     : https://prove2.me/theorems/3a2df128-4095-5e13-b77f-97785d3407e7
-- title:
--   T: highest Weight le span sup fock Coinvariants
-- statement:
--   The T construction uses the highest Weight le span sup fock Coinvariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariantsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariantsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_78.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariants
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.highestWeight_le_span_sup_fockCoinvariants : ∀ (P Q R S : ℕ) (x : ℚ) (μ' : Ix R S → ℚ), JointShape P Q R S (fun _ => x) μ' → ∃ f₀ : Formalism.BasicNotions.TH.Pol P Q R S, hwSub (fockAct2 P Q R S) μ' ≤ Submodule.span ℂ {f₀} ⊔ coinv P Q R S (x : ℂ) := by sorry
