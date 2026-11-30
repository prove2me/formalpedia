-- Prove2me | Theorems.hex_39.hex_74.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_heightConst
-- name    : GroundTheory.Automorphic.AutomorphicForm.one_le_heightConst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:18.504218+00:00
-- url     : https://prove2.me/theorems/3974bacc-0458-5c33-aae0-a937f631d4bc
-- title:
--   Automorphic Form: one le height Const
-- statement:
--   The Automorphic Form construction uses the one le height Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L172-L174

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

theorem GroundTheory.Automorphic.AutomorphicForm.one_le_heightConst : 1 ≤ heightConst K n := by sorry
