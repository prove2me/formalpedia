-- Prove2me | Theorems.hex_25.hex_68.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_vecMul_mem_unitBall_iff
-- name    : GroundTheory.Automorphic.GJGlobal.Modulus.vecMul_mem_unitBall_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:53.702138+00:00
-- url     : https://prove2.me/theorems/256872b3-3d5e-5baf-9752-facfdfd69876
-- title:
--   Modulus: vec Mul mem unit Ball iff
-- statement:
--   The Modulus construction uses the vec Mul mem unit Ball iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L207-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L207-L218

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.Modulus.vecMul_mem_unitBall_iff {k : GL (Fin n) 𝔸[K]}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n))) (x : Fin n → 𝔸[K]) :
    x ᵥ* (k : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ unitBall ↔ x ∈ unitBall := by sorry
