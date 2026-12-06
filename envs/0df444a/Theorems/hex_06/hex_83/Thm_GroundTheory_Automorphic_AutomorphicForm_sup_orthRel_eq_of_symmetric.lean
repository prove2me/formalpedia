-- Prove2me | Theorems.hex_06.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_sup_orthRel_eq_of_symmetric
-- name    : GroundTheory.Automorphic.AutomorphicForm.sup_orthRel_eq_of_symmetric
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:44:11.076655+00:00
-- url     : https://prove2.me/theorems/0683ef42-b1b1-595d-b88c-20a233cb61ab
-- title:
--   Automorphic Form: sup orth Rel eq of symmetric
-- statement:
--   The Automorphic Form construction uses the sup orth Rel eq of symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L243-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L243-L269

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

theorem GroundTheory.Automorphic.AutomorphicForm.sup_orthRel_eq_of_symmetric {ι : M →ₗ[ℂ] H} {Vc U : Submodule ℂ M} (hU : U ≤ Vc)
    (hinj : ∀ a ∈ Vc, ι a = 0 → a = 0) {T : Module.End ℂ M} (hTV : ∀ x ∈ Vc, T x ∈ Vc)
    (hT : ∀ x ∈ Vc, ∀ y ∈ Vc, inner ℂ (ι (T x)) (ι y) = inner ℂ (ι x) (ι (T y)))
    (hUT : ∀ u ∈ U, T u ∈ U)
    (h : ∀ v ∈ Vc, ∃ V₀ : Submodule ℂ M, V₀ ≤ Vc ∧ v ∈ V₀ ∧ (∀ z ∈ V₀, T z ∈ V₀) ∧
      (∀ x ∈ V₀, ∃ p : ℝ[X], aeval T (p.map (algebraMap ℝ ℂ)) x = 0 ∧
        FiniteDimensional ℂ (V₀ ⊓ LinearMap.ker (aeval T (p.map (algebraMap ℝ ℂ))) : Submodule ℂ M)) ∧
      ∀ u ∈ U, ∃ e ∈ U ⊓ V₀, ∀ w ∈ V₀, inner ℂ (ι u) (ι w) = inner ℂ (ι e) (ι w)) :
    U ⊔ orthRel ι Vc U = Vc := by sorry
