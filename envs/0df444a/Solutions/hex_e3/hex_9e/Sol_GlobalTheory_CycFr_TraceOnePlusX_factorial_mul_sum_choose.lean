-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.factorial_mul_sum_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:54.273166+00:00
-- url     : https://prove2.me/submissions/1f2cf5aa-54d9-4cb8-81f2-7d44f08744f4

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_81.hex_28.Thm_GlobalTheory_CycFr_TraceOnePlusX_sum_eval
import Theorems.hex_54.hex_35.Thm_GlobalTheory_CycFr_TraceOnePlusX_factorial_mul_choose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) (k : ℕ) (hk : k ≠ 0) (hk2 : k < l) :
    (k.factorial : ℤ_[l]) * ∑ δ ∈ D, Ring.choose (δ : ℤ_[l]) k =
      ((l - 1 : ℕ) : ℤ_[l]) * (descPochhammer ℤ_[l] k).coeff (l - 1) := by
  rw [Finset.mul_sum]
  simp_rw [factorial_mul_choose]
  apply sum_eval D hl hc hD
  · rwa [descPochhammer_natDegree]
  · rw [Polynomial.coeff_zero_eq_eval_zero]; exact descPochhammer_ne_zero_eval_zero _ hk
end GlobalTheory.CycFr.TraceOnePlusX
