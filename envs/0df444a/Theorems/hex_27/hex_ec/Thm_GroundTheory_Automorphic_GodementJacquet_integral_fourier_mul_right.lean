-- Prove2me | Theorems.hex_27.hex_ec.Thm_GroundTheory_Automorphic_GodementJacquet_integral_fourier_mul_right
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_fourier_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:12:18.243472+00:00
-- url     : https://prove2.me/theorems/27ecee28-0b50-5892-92d7-19ddf05a30e0
-- title:
--   Godement Jacquet: integral fourier mul right
-- statement:
--   The Godement Jacquet construction uses the integral fourier mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L80-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L80-L115

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.integral_fourier_mul_right {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {Φ Ψ : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ) (hΨ : IsSchwartzBruhat Ψ)
    (y : GL (Fin m) F) :
    ∫ X, localMatrixFourier ψ Φ X * Ψ (X * (y : Matrix (Fin m) (Fin m) F))
        ∂matrixMeasure (LocalField.selfDualMeasure ψ) =
      ∫ X, Φ ((y : Matrix (Fin m) (Fin m) F) * X) * localMatrixFourier ψ Ψ X
        ∂matrixMeasure (LocalField.selfDualMeasure ψ) := by sorry
