-- Prove2me | Theorems.hex_06.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_exists_mem_ne_zero
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.exists_mem_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:28:23.702036+00:00
-- url     : https://prove2.me/theorems/067fffcc-7fa7-5017-8a25-351453e5665f
-- title:
--   Cuspidal Automorphic Representation: exists mem ne zero
-- statement:
--   The Cuspidal Automorphic Representation construction uses the exists mem ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRepBasic.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRepBasic.lean#L29-L30

import Mathlib
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.exists_mem_ne_zero (π : CuspidalAutomorphicRepresentation K n) : ∃ φ ∈ π.carrier, φ ≠ 0 := by sorry
