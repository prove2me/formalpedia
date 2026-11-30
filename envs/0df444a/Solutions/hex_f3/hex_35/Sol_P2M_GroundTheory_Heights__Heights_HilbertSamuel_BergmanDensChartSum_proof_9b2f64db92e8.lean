-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_proof_9b2f64db92e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:40:37.769381+00:00
-- url     : https://prove2.me/submissions/691eea26-a708-4846-8ed9-3565bbec5043

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
import Theorems.hex_f5.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_continuous_ca700b804172
import Theorems.hex_15.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_continuous_of_smooth_ec061e6e58ad
import Theorems.hex_2a.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_integral_chart_term_1b5dd9d9096c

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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BergmanDensChartSum
theorem _root_.solution : BergmanDensChartSum.Statement := by
  intro D X _ _ _ _ _ A L W dV P g hg
  have := dV.isProb
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin A.n)),
      Integrable (fun x => P.χ j x * g x * bergmanDens W dV x) dV.μ :=
    fun j _ => (((BergmanDensChartSum.continuous_of_smooth (P.smooth j)).mul hg).mul
      (BergmanDensChartSum.bergmanDens_continuous W dV)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : (fun x => g x * bergmanDens W dV x) =
      fun x => ∑ j, P.χ j x * g x * bergmanDens W dV x := by
    funext x
    rw [← Finset.sum_mul, ← Finset.sum_mul, P.sum_eq_one x, one_mul]
  rw [hsum, integral_finsetSum _ hint, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => BergmanDensChartSum.integral_chart_term W dV P g hg j
end BergmanDensChartSum
end GroundTheory.Heights₂.Heights.HilbertSamuel
