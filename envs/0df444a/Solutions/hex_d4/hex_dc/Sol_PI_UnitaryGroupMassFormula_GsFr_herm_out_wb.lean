-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_out_wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:30:44.573723+00:00
-- url     : https://prove2.me/submissions/c75b44a3-bf9e-4b32-905e-a2d04bde02fc

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {v u : Fin (2 * r + k + 1) → ℂ}
    (hv : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → i.val ≤ r + k → v i = 0) (hu : inWb k r u) :
    herm (Hpk k r) v u = 0 := by
  unfold herm
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : r ≤ j.val ∧ j.val ≤ r + k
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
    by_cases hl : r ≤ l.val ∧ l.val ≤ r + k
    · rw [hv l hl.1 hl.2, mul_zero]
    · have h0 : Hpk k r j l = 0 := by
        simp only [Hpk]
        split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega) | (exfalso; apply hl; rw [← h3.2.2]; exact hj)
      rw [h0, zero_mul]
  · rw [hu j (by omega), star_zero, zero_mul]
end PI.UnitaryGroupMassFormula.GsFr
