-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.listProd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:49.758854+00:00
-- url     : https://prove2.me/submissions/39816406-c43b-4f84-97e7-e99a5906e828

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℚ M] {S : Submodule ℚ M} (L : List (Module.End ℚ M))
    (hL : ∀ f ∈ L, ∀ U ∈ S, f U ∈ S) : ∀ U ∈ S, L.prod U ∈ S := by
  induction L with
  | nil => intro U hU; simpa using hU
  | cons f L ih =>
    intro U hU
    rw [List.prod_cons, Module.End.mul_apply]
    exact hL f (by simp) _ (ih (fun g hg => hL g (by simp [hg])) U hU)
end GlobalTheory.LeviCut.GridScalarProof
