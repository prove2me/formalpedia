-- Prove2me | Theorems.hex_2d.hex_56.Thm_GlobalTheory_T_frobenius_mem_rigidFunctions_of_mem_invertEisenstein
-- name    : GlobalTheory.T.frobenius_mem_rigidFunctions_of_mem_invertEisenstein
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:08:03.625279+00:00
-- url     : https://prove2.me/theorems/2d56f765-fbeb-5f9f-8d12-332e743c29b0
-- title:
--   T: frobenius mem rigid Functions of mem invert Eisenstein
-- statement:
--   The T construction uses the frobenius mem rigid Functions of mem invert Eisenstein property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisenstein
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_mem_rigidFunctions_of_mem_invertEisenstein : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (k : ℝ), 1 / ((e : ℝ) * l) < k → ∀ f ∈ invE l e (A O K), frob K l f ∈ R O K l k := by sorry
