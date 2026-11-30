-- Prove2me | solution 1 for GlobalTheory.ExportSeries.flat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:25:43.209247+00:00
-- url     : https://prove2.me/submissions/584e4624-4776-4251-b84d-083690c364bc

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Theorems.hex_8e.hex_21.Thm_GlobalTheory_ExportSeries_topL_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.ExportSeries
variable {k R : Type} [CommRing k] [CommRing R] {r n : ℕ}
namespace GlobalTheory.ExportSeries
theorem _root_.solution (hr : r ≤ n) (ν : kˣ →* Rˣ) (g : GL (Fin r) k) (y : Matrix (Fin r) (Fin n) k) :
    flat ν ((g : Matrix (Fin r) (Fin r) k) * y) = ((ν (GeneralLinearGroup.det g) : Rˣ) : R) * flat ν y := by
  have hdet : (topL r ((g : Matrix (Fin r) (Fin r) k) * y)).det =
      (GeneralLinearGroup.det g : k) * (topL r y).det := by
    rw [topL_mul hr, Matrix.det_mul]
    rfl
  by_cases hu : IsUnit (topL r y).det
  · rw [flat_of_isUnit ν (u := GeneralLinearGroup.det g * hu.unit) (by rw [hdet, Units.val_mul, hu.unit_spec]),
      flat_of_isUnit ν (u := hu.unit) hu.unit_spec.symm, map_mul, Units.val_mul]
  · have hu' : ¬ IsUnit (topL r ((g : Matrix (Fin r) (Fin r) k) * y)).det := by
      rw [hdet, Units.isUnit_units_mul]
      exact hu
    rw [flat_of_not_isUnit ν hu', flat_of_not_isUnit ν hu, mul_zero]
end GlobalTheory.ExportSeries
