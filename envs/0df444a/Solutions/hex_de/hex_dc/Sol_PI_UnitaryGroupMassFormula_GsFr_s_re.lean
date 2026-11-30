-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:44:52.879868+00:00
-- url     : https://prove2.me/submissions/b7b59785-abb3-4b46-aa72-bd7ce500df02

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {f : E → ℂ} (hf : Sm f s) : Sm (fun x => (f x).re) s := by
  exact Complex.reCLM.contDiff.comp_contDiffOn hf
end PI.UnitaryGroupMassFormula.GsFr
