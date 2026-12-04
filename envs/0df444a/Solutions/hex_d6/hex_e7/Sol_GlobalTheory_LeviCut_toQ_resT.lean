-- Prove2me | solution 1 for GlobalTheory.LeviCut.toQ_resT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:27.863633+00:00
-- url     : https://prove2.me/submissions/ca780ac4-5e01-40b1-b34f-76e2574dc538

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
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
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (p q : ℕ) (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) :
    toQ p q (resT ℤ p q f) = resT ℚ p q (intQ (p + q) (p + q) f) := by
  have : (toQ p q).comp (resT ℤ p q).toRingHom = (resT ℚ p q).toRingHom.comp (map (Int.castRingHom ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int (((toQ p q).comp (resT ℤ p q).toRingHom).comp C)
        (((resT ℚ p q).toRingHom.comp (map (Int.castRingHom ℚ))).comp C)) r
    rintro ⟨i, j⟩
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [toQ, resT, resVarT, RingHom.toIntAlgHom_apply]
  exact RingHom.congr_fun this f
end GlobalTheory.LeviCut
