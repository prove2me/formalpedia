-- Prove2me | Theorems.hex_2d.hex_19.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_measurable_vecMul__6ea791f45fe2
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Modulus_measurable_vecMul__6ea791f45fe2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:27.074084+00:00
-- url     : https://prove2.me/theorems/2d1982af-f41a-42b0-9d35-3e326a98470d
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Modulus measurable vec Mul  6ea791f45fe2: P2 M Ground Theory Automorphic GJGlobal Modulus measurable vec Mul  6ea791f45fe2
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Modulus measurable vec Mul  6ea791f45fe2 construction uses the P2 M Ground Theory Automorphic GJGlobal Modulus measurable vec Mul  6ea791f45fe2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L85-L87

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

theorem P2M_GroundTheory_Automorphic_GJGlobal_Modulus_measurable_vecMul__6ea791f45fe2 (g : GL (Fin n) 𝔸[K]) :
    Measurable fun x : Fin n → 𝔸[K] => x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Modulus».«measurable_vecMul'» := P2M_GroundTheory_Automorphic_GJGlobal_Modulus_measurable_vecMul__6ea791f45fe2
