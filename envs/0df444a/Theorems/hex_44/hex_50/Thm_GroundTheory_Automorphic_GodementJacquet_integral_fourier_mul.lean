-- Prove2me | Theorems.hex_44.hex_50.Thm_GroundTheory_Automorphic_GodementJacquet_integral_fourier_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_fourier_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:17:48.205723+00:00
-- url     : https://prove2.me/theorems/4450223c-de89-44b9-8b64-7a0765e89cd1
-- title:
--   Godement Jacquet: integral fourier mul
-- statement:
--   The Godement Jacquet construction uses the integral fourier mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L38-L60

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

theorem GroundTheory.Automorphic.GodementJacquet.integral_fourier_mul {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {f g : Matrix (Fin m) (Fin m) F → ℂ} (hf : IsSchwartzBruhat f) (hg : IsSchwartzBruhat g) :
    ∫ W, localMatrixFourier ψ f W * g W ∂matrixMeasure (LocalField.selfDualMeasure ψ) =
      ∫ Z, f Z * localMatrixFourier ψ g Z ∂matrixMeasure (LocalField.selfDualMeasure ψ) := by sorry
