-- Prove2me | Theorems.hex_37.hex_e2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archProj_of_mem
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archProj_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:21.615372+00:00
-- url     : https://prove2.me/theorems/37e2a4a7-1f2e-57af-8922-0de1aaedbc5b
-- title:
--   Cuspidal Spectrum: arch Proj of mem
-- statement:
--   The Cuspidal Spectrum construction uses the arch Proj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L94-L97

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.archProj_of_mem {A : ArchUnits K n} (hA : archIncl K n A ∈ normOneGL K n) :
    archProj K n A = ⟨archIncl K n A, hA⟩ := by sorry
