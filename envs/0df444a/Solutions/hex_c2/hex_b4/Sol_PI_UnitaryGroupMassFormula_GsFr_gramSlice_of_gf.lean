-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gramSlice_of_gf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:46:23.867571+00:00
-- url     : https://prove2.me/submissions/755da693-c1fe-4ab5-b851-c3e3388bd461

import Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Theorems.hex_37.hex_47.Thm_PI_UnitaryGroupMassFormula_GsFr_gsSliceP_of_gf
import Theorems.hex_98.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gramSlice_of_slice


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
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hB : GfBase) (hS : GfSat) (hT : GfStab) (hL : GfLocal) : GramSlice :=
  gramSlice_of_slice (gsSliceP_of_gf hB hS hT hL)
end PI.UnitaryGroupMassFormula.GsFr
