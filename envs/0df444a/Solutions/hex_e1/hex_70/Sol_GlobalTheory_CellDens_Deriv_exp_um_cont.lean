-- Prove2me | solution 1 for GlobalTheory.CellDens.Deriv.exp_um_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:00.638138+00:00
-- url     : https://prove2.me/submissions/5b51c848-af46-479f-8ee2-4ba022721f76

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.CellDens.Deriv
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (L : E →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ) :
    Continuous (fun v => NormedSpace.exp (L v)) :=
  NormedSpace.exp_continuous.comp (LinearMap.toContinuousLinearMap L).continuous
end GlobalTheory.CellDens.Deriv
