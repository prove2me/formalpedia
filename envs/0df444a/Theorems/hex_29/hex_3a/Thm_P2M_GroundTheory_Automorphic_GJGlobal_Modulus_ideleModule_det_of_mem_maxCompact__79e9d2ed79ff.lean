-- Prove2me | Theorems.hex_29.hex_3a.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_ideleModule_det_of_mem_maxCompact__79e9d2ed79ff
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Modulus_ideleModule_det_of_mem_maxCompact__79e9d2ed79ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:27.716152+00:00
-- url     : https://prove2.me/theorems/293a75b7-f7ce-5b96-941f-4254bde607a3
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Modulus idele Module det of mem max Compact  79e9d2ed79ff: P2 M Ground Theory Automorphic GJGlobal Modulus idele Module det of mem max Compact  79e9d2ed79ff
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Modulus idele Module det of mem max Compact  79e9d2ed79ff construction uses the P2 M Ground Theory Automorphic GJGlobal Modulus idele Module det of mem max Compact  79e9d2ed79ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L242-L247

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

theorem P2M_GroundTheory_Automorphic_GJGlobal_Modulus_ideleModule_det_of_mem_maxCompact__79e9d2ed79ff {k : GL (Fin n) 𝔸[K]}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n))) :
    IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det k) = 1 := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Modulus».«ideleModule_det_of_mem_maxCompact'» := P2M_GroundTheory_Automorphic_GJGlobal_Modulus_ideleModule_det_of_mem_maxCompact__79e9d2ed79ff
