-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.fv_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:54.235654+00:00
-- url     : https://prove2.me/submissions/aa24cb6c-1332-4010-a697-b59409937e00

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_6b.hex_75.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_last
import Theorems.hex_01.hex_f0.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_X
import Theorems.hex_30.hex_4e.Thm_PI_UnitaryGroupMassFormula_GsFr_X_hi
import Theorems.hex_cb.hex_71.Thm_PI_UnitaryGroupMassFormula_GsFr_wb_hi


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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (b : Fin (r + 1)) :
    ∀ i : Fin (2 * r + k + 1), r + k < i.val → fvec k r z b i = 0 := by
  by_cases hb : b = Fin.last r
  · subst hb; rw [fv_last]; exact wb_hi hz
  · exact X_hi (fv_X z b hb)
end PI.UnitaryGroupMassFormula.GsFr
