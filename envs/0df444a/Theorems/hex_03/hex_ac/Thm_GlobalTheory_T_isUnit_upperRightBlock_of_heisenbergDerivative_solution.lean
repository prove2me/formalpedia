-- Prove2me | Theorems.hex_03.hex_ac.Thm_GlobalTheory_T_isUnit_upperRightBlock_of_heisenbergDerivative_solution
-- name    : GlobalTheory.T.isUnit_upperRightBlock_of_heisenbergDerivative_solution
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:57.860297+00:00
-- url     : https://prove2.me/theorems/03ac8e37-229a-5680-b1a9-355a8d18b3d1
-- title:
--   T: is Unit upper Right Block of heisenberg Derivative solution
-- statement:
--   The T construction uses the is Unit upper Right Block of heisenberg Derivative solution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnitUpperRightBlockOfHeisenbergDerivativeSolutStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnitUpperRightBlockOfHeisenbergDerivativeSolutStatement.lean#L8-L12

import Mathlib
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolut
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_9b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolutStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnit_upperRightBlock_of_heisenbergDerivative_solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ q, (∀ x, β x q = 0) → q = 0) →
    ∀ (J : (V × V) →ₗ[ℝ] (V × V)) (g : V → ℂ), Continuous g → g ≠ 0 →
    (∀ w x, GlobalTheory.GaussLine.dHeis β (J w) g x = Complex.I * GlobalTheory.GaussLine.dHeis β w g x) →
    IsUnit (GlobalTheory.FockFamily.blockB J) := by sorry
