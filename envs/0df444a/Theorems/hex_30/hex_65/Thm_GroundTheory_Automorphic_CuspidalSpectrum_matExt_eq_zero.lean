-- Prove2me | Theorems.hex_30.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_matExt_eq_zero
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.matExt_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:24:34.349187+00:00
-- url     : https://prove2.me/theorems/3065e8a2-0f87-5a3b-aec4-4cbbeb392fdd
-- title:
--   Cuspidal Spectrum: mat Ext eq zero
-- statement:
--   The Cuspidal Spectrum construction uses the mat Ext eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L141-L148

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.matExt_eq_zero {κ : archGroup K n → ℂ} {M : ArchMatrix K n}
    (hM : M ∉ (fun a : archGroup K n => ((a : ArchUnits K n) : ArchMatrix K n)) '' tsupport κ) :
    matExt K n κ M = 0 := by sorry
