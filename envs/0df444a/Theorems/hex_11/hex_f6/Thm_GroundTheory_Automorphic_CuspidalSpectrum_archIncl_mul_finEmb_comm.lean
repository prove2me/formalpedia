-- Prove2me | Theorems.hex_11.hex_f6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archIncl_mul_finEmb_comm
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archIncl_mul_finEmb_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:10.692145+00:00
-- url     : https://prove2.me/theorems/11f66546-7bf4-51f4-bc90-435feb68303f
-- title:
--   Cuspidal Spectrum: arch Incl mul fin Emb comm
-- statement:
--   The Cuspidal Spectrum construction uses the arch Incl mul fin Emb comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L36-L38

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archIncl_mul_finEmb_comm (A : ArchUnits K n) (u : AdelicGLn.FiniteAdelicGL K n) :
    archIncl K n A * finEmb K n u = finEmb K n u * archIncl K n A := by sorry
