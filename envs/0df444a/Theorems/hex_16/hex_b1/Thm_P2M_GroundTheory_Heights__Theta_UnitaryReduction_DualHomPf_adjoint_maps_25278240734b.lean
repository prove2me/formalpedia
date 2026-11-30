-- Prove2me | Theorems.hex_16.hex_b1.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_adjoint_maps_25278240734b
-- name    : P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_adjoint_maps_25278240734b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:01:50.660883+00:00
-- url     : https://prove2.me/theorems/16b172f4-a58a-4fe4-b139-1b3d63955a8c
-- title:
--   P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf adjoint maps 25278240734b: P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf adjoint maps 25278240734b
-- statement:
--   The P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf adjoint maps 25278240734b construction uses the P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf adjoint maps 25278240734b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L488-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L488-L499

import Mathlib
import Definitions.hex_ff.hex_54.Def_GroundTheory_HeightsAndTheta_Theta_UnitaryReduction_UnipotentRadicalPlaces
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.UnitaryReduction
open GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
open NumberField Module FunctionalEquationAlt FunctionalEquationAlt.MetSpace NumberField.InfinitePlace
open scoped InnerProductSpace nonZeroDivisors ComplexConjugate
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

theorem P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_adjoint_maps_25278240734b (X : H₁ →ₗ[ℂ] H₂) (K₁ : Submodule ℂ H₁) (K₂ : Submodule ℂ H₂)
    (h1 : ∀ y ∈ K₁ᗮ, X y = 0) (h2 : ∀ y, X y ∈ K₂) :
    (∀ y ∈ K₂ᗮ, LinearMap.adjoint X y = 0) ∧ ∀ y, LinearMap.adjoint X y ∈ K₁ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«UnitaryReduction».«DualHomPf».«adjoint_maps» := P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_adjoint_maps_25278240734b
