-- Prove2me | Theorems.hex_37.hex_85.Thm_GlobalTheory_T_charpoly_eq_of_monic_aeval_powers_linearIndependent
-- name    : GlobalTheory.T.charpoly_eq_of_monic_aeval_powers_linearIndependent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:47.428024+00:00
-- url     : https://prove2.me/theorems/3785fe2b-98cd-5389-b406-d97b2af5ad45
-- title:
--   T: charpoly eq of monic aeval powers linear Independent
-- statement:
--   The T construction uses the charpoly eq of monic aeval powers linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqOfMonicAevalPowersLinearIndependentStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqOfMonicAevalPowersLinearIndependentStatement.lean#L10-L11

import Mathlib
import Definitions.hex_79.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfMonicAevalPowersLinearIndependent
import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfMonicAevalPowersLinearIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.charpoly_eq_of_monic_aeval_powers_linearIndependent : ∀ (K : Type) [CommRing K] (n : ℕ) (X : Matrix (Fin n) (Fin n) K) (P : Polynomial K), P.Monic → P.natDegree = n → Polynomial.aeval X P = 0 → LinearIndependent K (fun i : Fin n => X ^ (i : ℕ)) → X.charpoly = P := by sorry
