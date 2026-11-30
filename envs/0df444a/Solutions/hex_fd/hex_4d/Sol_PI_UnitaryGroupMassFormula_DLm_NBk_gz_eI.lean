-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.gz_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:45.39413+00:00
-- url     : https://prove2.me/submissions/7f45f4c2-5133-4631-a704-994879e225fc

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_8b.hex_de.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_inWb_eI
import Theorems.hex_ff.hex_53.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_inWb_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
omit Bm S
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (g : B.Mat k r) (a : Fin r) :
    (g *ᵥ z) (eI k r a) = ∑ j, g (eI k r a) (wI k r j) * z (wI k r j) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_split]
  simp only [inWb_eI hz, inWb_esI hz, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
end PI.UnitaryGroupMassFormula.DLm.NBk
