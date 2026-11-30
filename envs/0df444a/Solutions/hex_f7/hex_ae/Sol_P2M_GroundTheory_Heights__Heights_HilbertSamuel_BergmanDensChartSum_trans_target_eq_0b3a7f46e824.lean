-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_target_eq_0b3a7f46e824
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:06.114843+00:00
-- url     : https://prove2.me/submissions/ceb92197-5b4c-495c-89f1-cee738bc662b

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
theorem _root_.solution (j k : Fin A.n) :
    ((A.chart j).symm.trans (A.chart k)).target =
      (A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart j).source := by
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
