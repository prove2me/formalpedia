-- Prove2me | Theorems.hex_42.hex_7b.Thm_GroundTheory_Automorphic_CuspidalSpectrum_toLp_mem
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.toLp_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:34:32.027138+00:00
-- url     : https://prove2.me/theorems/427b7f81-2bbb-5718-8d93-db92a82157fc
-- title:
--   Cuspidal Spectrum: to Lp mem
-- statement:
--   The Cuspidal Spectrum construction uses the to Lp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L34-L34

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.toLp_mem (v : CuspL2 μ) : toLp μ v ∈ cuspidalL2 μ := by sorry
