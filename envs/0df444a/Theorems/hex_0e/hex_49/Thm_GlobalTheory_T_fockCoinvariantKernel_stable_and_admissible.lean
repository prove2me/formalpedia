-- Prove2me | Theorems.hex_0e.hex_49.Thm_GlobalTheory_T_fockCoinvariantKernel_stable_and_admissible
-- name    : GlobalTheory.T.fockCoinvariantKernel_stable_and_admissible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:08:02.05858+00:00
-- url     : https://prove2.me/theorems/0e490f4a-81c2-51ce-a49a-224c0fa1626f
-- title:
--   T: fock Coinvariant Kernel stable and admissible
-- statement:
--   The T construction uses the fock Coinvariant Kernel stable and admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantKernelStableAndAdmissibleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantKernelStableAndAdmissibleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissible
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissibleStatement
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

theorem GlobalTheory.T.fockCoinvariantKernel_stable_and_admissible : ∀ (P Q R S : ℕ) (x : ℂ), Stab (fockAct2 P Q R S) (coinv P Q R S x) ∧ AdmMod (fockAct2 P Q R S) (coinv P Q R S x) := by sorry
