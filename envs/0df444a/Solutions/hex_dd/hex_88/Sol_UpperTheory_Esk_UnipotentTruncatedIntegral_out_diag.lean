-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.out_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:24:10.463946+00:00
-- url     : https://prove2.me/submissions/0f7f2fb9-8980-49dc-80d6-ca089217de96

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk
namespace UpperTheory.Esk.UnipotentTruncatedIntegral
theorem _root_.solution {F : Type} [Field F] (γ : GL (Fin 2) F) (h01 : γ 0 1 = 0) (h10 : γ 1 0 = 0) :
    ((γ : PG F).out) 0 1 = 0 ∧ ((γ : PG F).out) 1 0 = 0 := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (GL (Fin 2) F)) γ
  obtain ⟨z1, z2, _⟩ := center_entries z.2
  rw [hz]
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, z1, z2]
end UpperTheory.Esk.UnipotentTruncatedIntegral
