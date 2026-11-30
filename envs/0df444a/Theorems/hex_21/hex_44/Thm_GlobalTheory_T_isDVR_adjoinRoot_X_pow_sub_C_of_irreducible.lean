-- Prove2me | Theorems.hex_21.hex_44.Thm_GlobalTheory_T_isDVR_adjoinRoot_X_pow_sub_C_of_irreducible
-- name    : GlobalTheory.T.isDVR_adjoinRoot_X_pow_sub_C_of_irreducible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:55.373005+00:00
-- url     : https://prove2.me/theorems/2144817c-a625-4189-8f10-6066342217cf
-- title:
--   T: is DVR adjoin Root X pow sub C of irreducible
-- statement:
--   The T construction uses the is DVR adjoin Root X pow sub C of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootUniformiserIsDVRStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootUniformiserIsDVRStatement.lean#L8-L9

import Mathlib
import Definitions.hex_03.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootUniformiserIsDVR
import Mathlib
import Definitions.hex_c4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootUniformiserIsDVRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isDVR_adjoinRoot_X_pow_sub_C_of_irreducible : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ [IsDomain (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R))], IsDiscreteValuationRing (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) := by sorry
