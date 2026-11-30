-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:14.467084+00:00
-- url     : https://prove2.me/submissions/e3b5190f-868d-425e-92e0-aeb577f1bf19

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_ea.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Telescoping
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens chartPartMeasure
  existsPartition)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution : ∀ (m : ℕ) (c : Fin m → ℝ) (P : Fin m → LocPot X),
    (∀ i, IsPotential A (P i)) → IsPotential A (lincomb m c P)
  | 0, _, _, _ => ReciprocityTheory.AnForm.M.isPotential_ofFun A _ fun _ => contDiffOn_const
  | m + 1, c, P, hP => ReciprocityTheory.AnForm.M.isPotentialAdd A _ _
      (ReciprocityTheory.AnForm.M.isPotentialRsmul A (c 0) (P 0) (hP 0))
      (solution m _ _ fun i => hP i.succ)
end GroundTheory.Heights₂.Heights.AnalyticLimit
