-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_z_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:52.59391+00:00
-- url     : https://prove2.me/submissions/97e418e3-84aa-4391-83da-df07e739b56a

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_01.hex_ca.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ew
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
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (a : Fin r) :
    (unipotentBlockMatrix k r Bm S *ᵥ z) (eI k r a) = (Bm *ᵥ zW k r z) a := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_split]
  simp only [nb_ew, inWb_eI hz, inWb_esI hz, mul_zero, Finset.sum_const_zero, zero_add, add_zero, zW]
end PI.UnitaryGroupMassFormula.DLm.NBk
