-- Prove2me | Theorems.hex_01.hex_ab.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_maxCompact__6cf3f841995f
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_maxCompact__6cf3f841995f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:39.67089+00:00
-- url     : https://prove2.me/theorems/01ab8c32-8ef5-5e7d-97b4-94b762795dbf
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul max Compact  6cf3f841995f: P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul max Compact  6cf3f841995f
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul max Compact  6cf3f841995f construction uses the P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul max Compact  6cf3f841995f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L220-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L220-L240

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

theorem P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_maxCompact__6cf3f841995f {k : GL (Fin n) 𝔸[K]}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n))) :
    (adeleMeasurePi K).map (fun x => x ᵥ* (k : Matrix (Fin n) (Fin n) 𝔸[K])) =
      adeleMeasurePi K (ι := Fin n) := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Modulus».«map_vecMul_maxCompact'» := P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_maxCompact__6cf3f841995f
