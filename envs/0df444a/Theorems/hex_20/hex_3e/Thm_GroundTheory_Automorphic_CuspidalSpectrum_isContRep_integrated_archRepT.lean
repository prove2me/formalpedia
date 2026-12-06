-- Prove2me | Theorems.hex_20.hex_3e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isContRep_integrated_archRepT
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.isContRep_integrated_archRepT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:34:39.796509+00:00
-- url     : https://prove2.me/theorems/203e8e66-3334-5168-b718-affa8e8ff124
-- title:
--   Cuspidal Spectrum: is Cont Rep integrated arch Rep T
-- statement:
--   The Cuspidal Spectrum construction uses the is Cont Rep integrated arch Rep T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L96-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L96-L207

import Mathlib
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
set_option maxHeartbeats 1000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.isContRep_integrated_archRepT {w : CuspL2 μ} {W : normOneGL K n → ℂ}
    (hW : IsContRep μ (toLp μ w) W) {C : ℝ} (hWb : ∀ y, ‖W y‖ ≤ C)
    {γ : archGroup K n → ℂ} (hγ : Continuous γ) (hγc : HasCompactSupport γ) :
    IsContRep μ (toLp μ ((archRepT μ).integrated ν γ w))
      (fun y => ∫ a, γ a * W (y * archP K n a) ∂ν) := by sorry
