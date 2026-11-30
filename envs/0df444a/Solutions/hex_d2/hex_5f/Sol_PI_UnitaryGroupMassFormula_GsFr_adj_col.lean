-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.adj_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:24.070874+00:00
-- url     : https://prove2.me/submissions/cc8ba23f-9c75-427a-bef7-838a10ffe50a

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
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (a : Fin (r + 1)) (ha : a ≠ Fin.last r) :
    ∑ b, Z.adjugate b (Fin.last r) * Z a b = 0 := by
  have h := congrFun (congrFun (Matrix.mul_adjugate Z) a) (Fin.last r)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne ha, smul_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _
end PI.UnitaryGroupMassFormula.GsFr
