-- Prove2me | Theorems.hex_3d.hex_38.Thm_GlobalTheory_FockFamily_isUnit_blockB_of_solution
-- name    : GlobalTheory.FockFamily.isUnit_blockB_of_solution
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:21.924479+00:00
-- url     : https://prove2.me/theorems/3d385b9e-7866-5e70-9ce2-32a0348ff774
-- title:
--   Fock Family: is Unit block B of solution
-- statement:
--   The Fock Family construction uses the is Unit block B of solution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnitUpperRightBlockOfHeisenbergDerivativeSolut.lean#L31-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnitUpperRightBlockOfHeisenbergDerivativeSolut.lean#L31-L60

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FockFamily
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.FockFamily.isUnit_blockB_of_solution (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hβ : ∀ q, (∀ x, β x q = 0) → q = 0)
    (J : (V × V) →ₗ[ℝ] (V × V)) (g : V → ℂ) (hg : Continuous g) (hg0 : g ≠ 0)
    (hJ : ∀ w x, GlobalTheory.GaussLine.dHeis β (J w) g x = Complex.I * GlobalTheory.GaussLine.dHeis β w g x) :
    IsUnit (blockB J) := by sorry
