-- Prove2me | Theorems.hex_07.hex_ff.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConvFun_archProj_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archConvFun_archProj_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:11.050219+00:00
-- url     : https://prove2.me/theorems/07ff8db4-2ca8-5ae6-a039-ceb24793f5ad
-- title:
--   Cuspidal Spectrum: arch Conv Fun arch Proj mul
-- statement:
--   The Cuspidal Spectrum construction uses the arch Conv Fun arch Proj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L179-L187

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
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.archConvFun_archProj_mul (C : ArchUnits K n) (g : normOneGL K n → ℂ) (w : normOneGL K n) :
    archConvFun ν β g (archProj K n C * w) =
      ∫ A, (β ((C * A : ArchUnits K n) : ArchMatrix K n) : ℂ) *
        g ((archProj K n A)⁻¹ * w) ∂ν := by sorry
