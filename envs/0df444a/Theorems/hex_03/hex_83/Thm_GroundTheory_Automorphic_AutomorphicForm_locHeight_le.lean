-- Prove2me | Theorems.hex_03.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_le
-- name    : GroundTheory.Automorphic.AutomorphicForm.locHeight_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:19.93101+00:00
-- url     : https://prove2.me/theorems/03838971-aa53-5060-acf9-9e830a6ee408
-- title:
--   Automorphic Form: loc Height le
-- statement:
--   The Automorphic Form construction uses the loc Height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L43-L53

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

theorem GroundTheory.Automorphic.AutomorphicForm.locHeight_le {g : GL (Fin n) E} {c : ℝ} (hc : 1 ≤ c)
    (h₁ : ∀ i j, ‖(g : Matrix (Fin n) (Fin n) E) i j‖ ≤ c)
    (h₂ : ∀ i j, ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j‖ ≤ c) :
    locHeight g ≤ c := by sorry
