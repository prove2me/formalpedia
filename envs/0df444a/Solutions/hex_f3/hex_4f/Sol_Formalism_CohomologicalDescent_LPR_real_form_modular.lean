-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.real_form_modular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:06:24.515866+00:00
-- url     : https://prove2.me/submissions/50265c77-e82b-43a8-86e3-66927f3669d4

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Theorems.hex_59.hex_c5.Thm_Formalism_CohomologicalDescent_LPR_diagonal_transfer
import Theorems.hex_1f.hex_49.Thm_Formalism_CohomologicalDescent_LPR_euler_diagonal
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_62.hex_4f.Thm_Formalism_CohomologicalDescent_LR_formB_apply
import Theorems.hex_a9.hex_65.Thm_Formalism_CohomologicalDescent_LR_hw_norm_pos
import Theorems.hex_60.hex_6b.Thm_Formalism_CohomologicalDescent_LR_real_contragredient
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
namespace Formalism.CohomologicalDescent.LPR
theorem _root_.solution : RealFormMod := by
  intro p q w lam2
  refine ⟨generators_satisfy_gl_relations _, ?_, ?_, ?_, ?_⟩
  · intro x y
    show formB p q w lam2 x y = formB p q w lam2 y x
    rw [formB_apply, formB_apply, fock_symm]
  · intro x hx
    show 0 < formB p q w lam2 x x
    rw [formB_apply]
    refine div_pos ((fockQPos _ ((x : VQ p q w lam2) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) ((x : VQ p q w lam2) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ)).2 ?_) (hw_norm_pos _)
    intro h0
    exact hx (Subtype.ext (Subtype.ext h0))
  · intro a b x y
    exact real_contragredient p q w lam2 (Sum.inr a) (Sum.inr b) x y
  · intro a
    refine diagonal_transfer ℚ _ _
      ((dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype ∘ₗ (rationalBlockModuleSetting p q w lam2).W.subtype)
      _ (der (p + q) (p + q) (idx p q (Sum.inr a)) (idx p q (Sum.inr a)) : Module.End ℚ (MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ)) ?_ ?_ (euler_diagonal _ _ _)
    · exact (Subtype.val_injective).comp Subtype.val_injective
    · intro x; rfl
end Formalism.CohomologicalDescent.LPR
