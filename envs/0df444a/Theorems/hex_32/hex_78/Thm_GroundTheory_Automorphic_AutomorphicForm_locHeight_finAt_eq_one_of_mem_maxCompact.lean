-- Prove2me | Theorems.hex_32.hex_78.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_finAt_eq_one_of_mem_maxCompact
-- name    : GroundTheory.Automorphic.AutomorphicForm.locHeight_finAt_eq_one_of_mem_maxCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:16.182303+00:00
-- url     : https://prove2.me/theorems/3278979e-55a5-5e82-a01b-0d1da569b8d2
-- title:
--   Automorphic Form: loc Height fin At eq one of mem max Compact
-- statement:
--   The Automorphic Form construction uses the loc Height fin At eq one of mem max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L228-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L228-L230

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

theorem GroundTheory.Automorphic.AutomorphicForm.locHeight_finAt_eq_one_of_mem_maxCompact {k : AdelicGLn.AdelicGL K n}
    (hk : k ∈ maxCompact) (v : HeightOneSpectrum (𝓞 K)) : locHeight (finAt v k) = 1 := by sorry
