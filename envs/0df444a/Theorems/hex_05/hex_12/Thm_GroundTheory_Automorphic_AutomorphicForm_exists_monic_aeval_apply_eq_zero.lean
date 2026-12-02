-- Prove2me | Theorems.hex_05.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_monic_aeval_apply_eq_zero
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_monic_aeval_apply_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:42.674515+00:00
-- url     : https://prove2.me/theorems/0512eec0-b458-59c3-834e-c1f49880251a
-- title:
--   Automorphic Form: exists monic aeval apply eq zero
-- statement:
--   The Automorphic Form construction uses the exists monic aeval apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L19-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L19-L75

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing

theorem GroundTheory.Automorphic.AutomorphicForm.exists_monic_aeval_apply_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : Module.End ℂ M) (V : Submodule ℂ M) [FiniteDimensional ℂ V] (hV : ∀ w ∈ V, T w ∈ V)
    {v : M} (hv : v ∈ V) :
    ∃ P : Polynomial ℂ, P.Monic ∧ 0 < P.natDegree ∧ Polynomial.aeval T P v = 0 := by sorry
