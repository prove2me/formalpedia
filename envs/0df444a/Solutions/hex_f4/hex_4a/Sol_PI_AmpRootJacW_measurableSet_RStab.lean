-- Prove2me | solution 1 for PI.AmpRootJacW.measurableSet_RStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:13:40.382569+00:00
-- url     : https://prove2.me/submissions/2b6014de-6f0a-4ed4-abe4-92e1f8ba2416

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Theorems.hex_ec.hex_db.Thm_PI_AmpRootJacW_isClosed_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpRootJacW
theorem _root_.solution (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    MeasurableSet {x : Mt k r | Matrix.of x ∈ RStab k r g} := by
  have hf : Continuous (fun x : Mt k r => (fun i j => (g⁻¹ * Matrix.of x * g) i j : Mt k r)) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h2 : IsClosed {x : Mt k r | g⁻¹ * Matrix.of x * g ∈ Nset k r} := isClosed_N.preimage hf
  exact (isClosed_N.inter h2).measurableSet
end PI.AmpRootJacW
