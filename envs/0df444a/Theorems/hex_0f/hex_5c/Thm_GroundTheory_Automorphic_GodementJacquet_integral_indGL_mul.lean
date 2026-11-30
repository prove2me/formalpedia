-- Prove2me | Theorems.hex_0f.hex_5c.Thm_GroundTheory_Automorphic_GodementJacquet_integral_indGL_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_indGL_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:50.021673+00:00
-- url     : https://prove2.me/theorems/0f5c7906-2229-5e8e-866f-37848a199fe7
-- title:
--   Godement Jacquet: integral ind GL mul
-- statement:
--   The Godement Jacquet construction uses the integral ind GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L89-L101

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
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
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.integral_indGL_mul (μ : Measure (GL (Fin m) F)) {S : Set (GL (Fin m) F)}
    (hS : MeasurableSet S) {f : GL (Fin m) F → ℂ} {x₀ : GL (Fin m) F}
    (hf : ∀ g ∈ S, f g = f x₀) :
    ∫ g, indGL S (g : Matrix (Fin m) (Fin m) F) * f g ∂μ = μ.real S * f x₀ := by sorry
