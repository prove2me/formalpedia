-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:58:16.933053+00:00
-- url     : https://prove2.me/submissions/bf9add5b-63cc-4114-b54c-751935690706

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Theorems.hex_b2.hex_f7.Thm_PI_UnitaryGroupMassFormula_GsFr_s_det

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
theorem _root_.solution {p : ℕ} {M : E → Matrix (Fin p) (Fin p) ℂ} (h : ∀ i j, Sm (fun x => M x i j) s) (a b : Fin p) :
    Sm (fun x => (M x).adjugate a b) s := by
  simp only [Matrix.adjugate_apply]
  refine s_det fun i j => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hi : i = b
  · simp only [hi, if_true]
    exact contDiffOn_const
  · simp only [hi, if_false]
    exact h i j
end PI.UnitaryGroupMassFormula.GsFr
