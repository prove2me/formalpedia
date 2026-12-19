-- Prove2me | Theorems.hex_20.hex_8a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_isSupercuspidalAt_iff
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.isSupercuspidalAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:02.54294+00:00
-- url     : https://prove2.me/theorems/208aa40d-9fda-5548-9270-0c5d6915a299
-- title:
--   Cuspidal Automorphic Representation: is Supercuspidal At iff
-- statement:
--   The Cuspidal Automorphic Representation construction uses the is Supercuspidal At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean#L52-L60

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum Parabolic
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable (π : CuspidalAutomorphicRepresentation K n)

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.isSupercuspidalAt_iff (v : HeightOneSpectrum (𝓞 K)) :
    π.IsSupercuspidalAt v ↔ ∀ D : AdelicDecomposition π.toModule, IsSupercuspidal (D.finite.π v) := by sorry
