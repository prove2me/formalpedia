-- Prove2me | Theorems.hex_14.hex_2d.Thm_P2M_GroundTheory_Heights__Theta_exists_not_mem_range_b45f5fd1c0af
-- name    : P2M_GroundTheory_Heights__Theta_exists_not_mem_range_b45f5fd1c0af
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:43:33.280504+00:00
-- url     : https://prove2.me/theorems/142d935e-a880-419f-9044-ca35c8963154
-- title:
--   P2 M Ground Theory Heights  Theta exists not mem range b45f5fd1c0af: P2 M Ground Theory Heights  Theta exists not mem range b45f5fd1c0af
-- statement:
--   The P2 M Ground Theory Heights  Theta exists not mem range b45f5fd1c0af construction uses the P2 M Ground Theory Heights  Theta exists not mem range b45f5fd1c0af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/CMDatum.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/CMDatum.lean#L32-L39

import Mathlib
import Definitions.hex_2f.hex_b6.Def_GroundTheory_AutomorphicForms_QuadraticConj
import Definitions.hex_b0.hex_b7.Def_GroundTheory_HeightsAndTheta_Theta_CMDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField GroundTheory.Automorphic
variable (F E : Type*) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E]
  [IsTotallyComplex E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {F E}

theorem P2M_GroundTheory_Heights__Theta_exists_not_mem_range_b45f5fd1c0af : ∃ x : E, x ∉ Set.range (algebraMap F E) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«exists_not_mem_range» := P2M_GroundTheory_Heights__Theta_exists_not_mem_range_b45f5fd1c0af
