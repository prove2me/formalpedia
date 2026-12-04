-- Prove2me | Theorems.hex_1e.hex_13.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_smul_archRepT
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.integrable_smul_archRepT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:34:33.462764+00:00
-- url     : https://prove2.me/theorems/1e13c94f-aab9-5e50-a666-46ff13f9b7dd
-- title:
--   Cuspidal Spectrum: integrable smul arch Rep T
-- statement:
--   The Cuspidal Spectrum construction uses the integrable smul arch Rep T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L82-L85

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.integrable_smul_archRepT {γ : archGroup K n → ℂ} (hγ : Continuous γ)
    (hγc : HasCompactSupport γ) (w : CuspL2 μ) :
    Integrable (fun a => γ a • archRepT μ a w) ν := by sorry
