-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gfSat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:14:36.956052+00:00
-- url     : https://prove2.me/submissions/5aba0621-4d7e-4527-8cf9-2d70977b181d

import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Theorems.hex_6a.hex_c0.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_satOm__11d78822b776
import Theorems.hex_86.hex_dd.Thm_PI_UnitaryGroupMassFormula_GsFr_gfSat_of
import Theorems.hex_0e.hex_c8.Thm_PI_UnitaryGroupMassFormula_GsFr_satOm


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
theorem _root_.solution : GfSat := gfSat_of satOm satOm'
end PI.UnitaryGroupMassFormula.GsFr
