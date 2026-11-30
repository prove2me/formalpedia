-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.vmv_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:33.198329+00:00
-- url     : https://prove2.me/submissions/972269ff-afb0-4a04-95f8-7551f6fb35d7

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet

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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (u v : Fin m → ℂ) :
    vecMulVec u (star u ᵥ* H) *ᵥ v = herm H v u • u := by
  have e : herm H v u = (star u ᵥ* H) ⬝ᵥ v := by unfold herm; rw [dotProduct_mulVec]
  rw [e]
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
end PI.UnitaryGroupMassFormula.GsFr
