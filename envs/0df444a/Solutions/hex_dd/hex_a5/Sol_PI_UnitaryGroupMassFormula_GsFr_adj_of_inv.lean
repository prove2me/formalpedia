-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.adj_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:47.330962+00:00
-- url     : https://prove2.me/submissions/080bbb78-97cd-4b32-82bf-618993d2e0b4

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI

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
theorem _root_.solution {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ} (hd : U.det = 1) (hVU : U * V = 1) :
    U.adjugate = V := by
  calc U.adjugate = U.adjugate * (U * V) := by rw [hVU, Matrix.mul_one]
    _ = (U.adjugate * U) * V := by rw [Matrix.mul_assoc]
    _ = V := by rw [Matrix.adjugate_mul, hd, one_smul, Matrix.one_mul]
end PI.UnitaryGroupMassFormula.GsFr
