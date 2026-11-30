-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminant.alt_sum_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:41.841169+00:00
-- url     : https://prove2.me/submissions/974cf05b-8e64-4061-b634-85146e29da30

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_MixedDiscriminant_alt_sum_eq_det
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}
namespace GlobalTheory.MixedDiscriminant
theorem _root_.solution (N R Q : Matrix (Fin n) (Fin n) ℂ) (p : Equiv.Perm (Fin n))
    (h : ∀ i k, N i k = ∑ a, Q a i * R a k) :
    ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ k, N (t (p k)) k =
      Q.det * ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ k, R (t (p k)) k := by
  rw [alt_sum_eq_det, alt_sum_eq_det, ← det_transpose Q, ← det_mul]
  congr 1
  ext i k
  simp [h, mul_apply]
end GlobalTheory.MixedDiscriminant
