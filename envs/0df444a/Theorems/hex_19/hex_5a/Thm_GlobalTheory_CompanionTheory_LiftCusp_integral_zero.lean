-- Prove2me | Theorems.hex_19.hex_5a.Thm_GlobalTheory_CompanionTheory_LiftCusp_integral_zero
-- name    : GlobalTheory.CompanionTheory.LiftCusp.integral_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:07.002838+00:00
-- url     : https://prove2.me/theorems/195a6f21-85be-5176-83ae-e1568c418521
-- title:
--   Lift Cusp: integral zero
-- statement:
--   The Lift Cusp construction uses the integral zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L345-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L345-L405

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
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
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GlobalTheory.CompanionTheory.LiftCusp.integral_zero (f : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) (γ : GL (Fin 2) ℚ)
    {h : GL (Fin 2) ℝ} (hdet : 0 < ((toReal γ)⁻¹ * h).det.val) {M : ℕ} (hM : 0 < M)
    (hp₁ : ∃ s ∈ Gamma1 N, Matrix.SpecialLinearGroup.mapGL ℝ s * toReal γ⁻¹ = toReal γ⁻¹ * unipReal (M : ℝ))
    (hp₂ : ∃ s ∈ Gamma1 N, Matrix.SpecialLinearGroup.mapGL ℝ s * toReal (γ⁻¹ * epsilon) =
      toReal (γ⁻¹ * epsilon) * unipReal (M : ℝ)) :
    ∫ t in (0 : ℝ)..M, archLift k f ((toReal γ)⁻¹ * (unipReal t * h)) = 0 := by sorry
