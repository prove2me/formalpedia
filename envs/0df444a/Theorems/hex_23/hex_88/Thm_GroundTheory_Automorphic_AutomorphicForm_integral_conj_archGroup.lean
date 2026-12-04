-- Prove2me | Theorems.hex_23.hex_88.Thm_GroundTheory_Automorphic_AutomorphicForm_integral_conj_archGroup
-- name    : GroundTheory.Automorphic.AutomorphicForm.integral_conj_archGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:59.11713+00:00
-- url     : https://prove2.me/theorems/2388b7d9-1197-5c02-b431-bad2cae84d50
-- title:
--   Automorphic Form: integral conj arch Group
-- statement:
--   The Automorphic Form construction uses the integral conj arch Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchHaar.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchHaar.lean#L120-L125

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology Filter Set IsDedekindDomain NumberField
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.AutomorphicForm.integral_conj_archGroup (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : archGroup K n → E) (k : archGroup K n) :
    ∫ a, f (k * a * k⁻¹) ∂ν = ∫ a, f a ∂ν := by sorry
