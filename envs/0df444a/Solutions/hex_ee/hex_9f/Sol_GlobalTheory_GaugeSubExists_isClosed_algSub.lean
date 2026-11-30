-- Prove2me | solution 1 for GlobalTheory.GaugeSubExists.isClosed_algSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:52.187101+00:00
-- url     : https://prove2.me/submissions/c5ec0226-2c4e-42cc-99e8-f3e8b88a652c

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_GaugeConst_continuous_uMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubExists
open GlobalTheory.GaugeConst
variable {n : ℕ}
namespace GlobalTheory.GaugeSubExists
theorem _root_.solution (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) : IsClosed (algSub ε A hA : Set (UJ ε)) :=
  A.closed_of_finiteDimensional.preimage ((continuous_uMat ε).sub continuous_const)
end GlobalTheory.GaugeSubExists
