-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_continuous_ca700b804172
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:07.27257+00:00
-- url     : https://prove2.me/submissions/db5b9333-6340-4422-bbd9-6d27553c84b7

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
import Theorems.hex_7b.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_densIn_eq_19a05acb1aac
import Theorems.hex_4e.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_densIn_continuousAt_2e1b25e48665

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
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) :
    Continuous (bergmanDens W dV) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx : x ∈ (A.chart (chartIdx A x)).source := Classical.choose_spec (A.cover x)
  have hev : densIn W dV (chartIdx A x) =ᶠ[𝓝 x] bergmanDens W dV := by
    filter_upwards [(A.chart (chartIdx A x)).open_source.mem_nhds hx] with x' hx'
    exact densIn_eq W dV _ _ ⟨hx', Classical.choose_spec (A.cover x')⟩
  exact (densIn_continuousAt W dV _ hx).congr hev
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
