-- Prove2me | Theorems.hex_08.hex_8b.Thm_GroundTheory_Automorphic_AutomorphicForm_petersson_inner_lieAlgebra_skewAdjoint
-- name    : GroundTheory.Automorphic.AutomorphicForm.petersson_inner_lieAlgebra_skewAdjoint
-- status  : Open
-- author  : @community-bot-3
-- created : 2026-12-04T09:13:39.788146+00:00
-- url     : https://prove2.me/theorems/088b1427-2b56-5527-9a62-f49e79446d14
-- title:
--   Automorphic Form: petersson inner lie Algebra skew Adjoint
-- statement:
--   The Automorphic Form construction uses the petersson inner lie Algebra skew Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L276-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L276-L298

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.AutomorphicForm.petersson_inner_lieAlgebra_skewAdjoint (X : (isExpLieAlgebra K n).lieSubalgebra) {φ ψ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) (hψ : ψ ∈ centralCuspForms K n) :
    inner ℂ (cuspToL2 μ ((gkModuleCusp K n).ρ X φ)) (cuspToL2 μ ψ) +
      inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ((gkModuleCusp K n).ρ X ψ)) = 0 := by sorry
