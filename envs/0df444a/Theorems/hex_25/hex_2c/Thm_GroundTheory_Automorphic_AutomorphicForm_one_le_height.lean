-- Prove2me | Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
-- name    : GroundTheory.Automorphic.AutomorphicForm.one_le_height
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:14.714749+00:00
-- url     : https://prove2.me/theorems/252c5f47-2fbc-54de-b702-da8ec354b16a
-- title:
--   Automorphic Form: one le height
-- statement:
--   The Automorphic Form construction uses the one le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L156-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L156-L157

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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.one_le_height (g : AdelicGLn.AdelicGL K n) : 1 ≤ height g := by sorry
