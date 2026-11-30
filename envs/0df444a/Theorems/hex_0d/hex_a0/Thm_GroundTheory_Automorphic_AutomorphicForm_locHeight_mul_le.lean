-- Prove2me | Theorems.hex_0d.hex_a0.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_mul_le
-- name    : GroundTheory.Automorphic.AutomorphicForm.locHeight_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:17.03913+00:00
-- url     : https://prove2.me/theorems/0da05de2-dc4c-5e10-8b0b-85bfcf25e6dc
-- title:
--   Automorphic Form: loc Height mul le
-- statement:
--   The Automorphic Form construction uses the loc Height mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L76-L96

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.locHeight_mul_le (g h : GL (Fin n) E) :
    locHeight (g * h) ≤ max 1 (n : ℝ) * locHeight g * locHeight h := by sorry
