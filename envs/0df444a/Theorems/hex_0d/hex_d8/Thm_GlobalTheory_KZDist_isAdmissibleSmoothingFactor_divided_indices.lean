-- Prove2me | Theorems.hex_0d.hex_d8.Thm_GlobalTheory_KZDist_isAdmissibleSmoothingFactor_divided_indices
-- name    : GlobalTheory.KZDist.isAdmissibleSmoothingFactor_divided_indices
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:38:12.441926+00:00
-- url     : https://prove2.me/theorems/0dd8cc42-a833-42d6-a172-f1f8e65499e1
-- title:
--   KZDist: is Admissible Smoothing Factor divided indices
-- statement:
--   The KZDist construction uses the is Admissible Smoothing Factor divided indices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAdmissibleSmoothingFactorDividedIndices.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAdmissibleSmoothingFactorDividedIndices.lean#L13-L23

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ba.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SgDistribution
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Definitions.hex_b7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAdmissibleSmoothingFactorDividedIndices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
noncomputable section
open GlobalTheory GlobalTheory.KZDist

theorem GlobalTheory.KZDist.isAdmissibleSmoothingFactor_divided_indices (c m : ℕ) (x : Fin 2 → ℚ) (a b : ℕ) (hA : admitted c x) (hm : 0 < m) :
    admitted c ![(x 0 + a) / m, (x 1 + b) / m] := by sorry
