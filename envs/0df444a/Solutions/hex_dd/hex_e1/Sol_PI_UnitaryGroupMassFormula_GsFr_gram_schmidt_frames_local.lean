-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gram_schmidt_frames_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:49:37.30257+00:00
-- url     : https://prove2.me/submissions/1d4033e6-78d5-42e3-af5a-ad3e15910b09

import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Definitions.hex_93.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
import Theorems.hex_0b.hex_46.Thm_PI_UnitaryGroupMassFormula_GsFr_locA
import Theorems.hex_9a.hex_21.Thm_PI_UnitaryGroupMassFormula_GsFr_gsFrames_of_loc
import Theorems.hex_7e.hex_31.Thm_PI_UnitaryGroupMassFormula_GsFr_locB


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution : GsFrames := gsFrames_of_loc locB locA
end PI.UnitaryGroupMassFormula.GsFr
