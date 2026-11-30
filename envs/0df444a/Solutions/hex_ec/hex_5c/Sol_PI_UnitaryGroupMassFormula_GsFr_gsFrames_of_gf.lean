-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_gf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:25.043131+00:00
-- url     : https://prove2.me/submissions/d21541e7-09bb-4f7d-a0ad-e8c92afc8af9

import Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Theorems.hex_37.hex_47.Thm_PI_UnitaryGroupMassFormula_GsFr_gsSliceP_of_gf
import Theorems.hex_62.hex_a4.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gsFrames_of_slice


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
theorem _root_.solution (hB : GfBase) (hS : GfSat) (hT : GfStab) (hL : GfLocal) : GsFrames :=
  gsFrames_of_slice (gsSliceP_of_gf hB hS hT hL)
end PI.UnitaryGroupMassFormula.GsFr
