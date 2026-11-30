-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.xcof_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:02.524408+00:00
-- url     : https://prove2.me/submissions/f53334f4-2a90-4a53-a8dd-3bee848b5933

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Theorems.hex_9a.hex_2e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_bvec_eI
import Theorems.hex_da.hex_4f.Thm_PI_UnitaryGroupMassFormula_GsFr_fvec_lt
import Theorems.hex_d2.hex_5f.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_col
import Theorems.hex_5a.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_lt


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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (y : B.Mat k r) (a : Fin r) :
    xcof k r z z' y (esI k r a) = 0 := by
  unfold xcof
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hrow : ∀ b, (y *ᵥ fvec k r z' b) (esI k r a) = Zhat k r z z' y ⟨a.val, by omega⟩ b := by
    intro b
    rw [← herm_bvec_eI (y *ᵥ fvec k r z' b) a, ← fvec_lt z a]
    rfl
  simp only [hrow]
  exact adj_col _ _ (by rw [Ne, Fin.ext_iff, Fin.val_last]; exact Nat.ne_of_lt a.isLt)
end PI.UnitaryGroupMassFormula.GsFr
