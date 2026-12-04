-- Prove2me | solution 1 for GlobalTheory.LeviCut.NablaStr.coeff_der_diag_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:40:04.142161+00:00
-- url     : https://prove2.me/submissions/b48d6aaf-4a4c-40ac-b110-15e13d03a046

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleStructureGlProof
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_5e.hex_47.Thm_Formalism_GradedWeylDivisibility_lgraded_coeff_euler
import Theorems.hex_a0.hex_ae.Thm_Formalism_GradedWeylDivisibility_lgraded_weight_rowW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
open GlobalTheory.LeviCut.NablaStr
namespace GlobalTheory.LeviCut.NablaStr
theorem _root_.solution {r n : ℕ} (a : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) (m : Fin r × Fin n →₀ ℕ) :
    coeff m (Formalism.CohomologicalDescent.LR.der r n a a f) = ((Finsupp.weight (rowW r n) m a : ℕ) : ℚ) * coeff m f := by
  rw [← Formalism.CohomologicalDescent.LR.rowDiv_one, lgraded_coeff_euler, lgraded_weight_rowW]
end GlobalTheory.LeviCut.NablaStr
