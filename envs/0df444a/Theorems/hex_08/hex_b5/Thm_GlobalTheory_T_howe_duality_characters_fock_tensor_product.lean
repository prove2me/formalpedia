-- Prove2me | Theorems.hex_08.hex_b5.Thm_GlobalTheory_T_howe_duality_characters_fock_tensor_product
-- name    : GlobalTheory.T.howe_duality_characters_fock_tensor_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:21.340649+00:00
-- url     : https://prove2.me/theorems/08b5b372-31fb-502c-aa66-8036b13083b2
-- title:
--   T: howe duality characters fock tensor product
-- statement:
--   The T construction uses the howe duality characters fock tensor product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweDualityCharactersFockTensorProductStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweDualityCharactersFockTensorProductStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityCharactersFockTensorProduct
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityCharactersFockTensorProductStatement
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

theorem GlobalTheory.T.howe_duality_characters_fock_tensor_product : ∀ (T : Type) [Fintype T] [DecidableEq T] (P Q R S : T → ℕ) (x : T → ℂ), HoweAlg (fun w => actAt (V := fun w => Formalism.BasicNotions.TH.Pol (P w) (Q w) (R w) (S w)) w (fockAct2 (P w) (Q w) (R w) (S w))) (tensAny fun w => coinv (P w) (Q w) (R w) (S w) (x w)) := by sorry
