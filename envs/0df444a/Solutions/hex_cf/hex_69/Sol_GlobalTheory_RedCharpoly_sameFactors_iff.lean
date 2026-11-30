-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.sameFactors_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:45.986455+00:00
-- url     : https://prove2.me/submissions/ef216775-41ef-4e88-ab3f-37de03da5a58

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_df.hex_47.Thm_GlobalTheory_RedCharpoly_sameFactors_transfer
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {A B M M₁ : Type} [Ring A] [Ring B] [AddCommGroup M] [Module A M] [AddCommGroup M₁] [Module B M₁]
variable {N N₁ : Type} [AddCommGroup N] [Module A N] [AddCommGroup N₁] [Module B N₁]
namespace GlobalTheory.RedCharpoly
theorem _root_.solution (e : M ≃+ M₁) (e' : N ≃+ N₁)
    (h1 : ∀ a : A, ∃ b : B, (∀ x, e (a • x) = b • e x) ∧ ∀ x, e' (a • x) = b • e' x)
    (h2 : ∀ b : B, ∃ a : A, (∀ x, e (a • x) = b • e x) ∧ ∀ x, e' (a • x) = b • e' x) :
    SameFactors A M N ↔ SameFactors B M₁ N₁ := by
  refine ⟨sameFactors_transfer e e' h1 h2, sameFactors_transfer e.symm e'.symm (fun b => ?_) (fun a => ?_)⟩
  · obtain ⟨a, ha, ha'⟩ := h2 b
    exact ⟨a, fun x => by rw [AddEquiv.symm_apply_eq, ha, AddEquiv.apply_symm_apply],
      fun x => by rw [AddEquiv.symm_apply_eq, ha', AddEquiv.apply_symm_apply]⟩
  · obtain ⟨b, ha, ha'⟩ := h1 a
    exact ⟨b, fun x => by rw [AddEquiv.symm_apply_eq, ha, AddEquiv.apply_symm_apply],
      fun x => by rw [AddEquiv.symm_apply_eq, ha', AddEquiv.apply_symm_apply]⟩
end GlobalTheory.RedCharpoly
