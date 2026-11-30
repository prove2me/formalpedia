-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.energy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:03:10.948157+00:00
-- url     : https://prove2.me/submissions/aafec267-f96d-4716-a6f4-f505c5fd43a7

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_3c.hex_31.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_cont
import Theorems.hex_8b.hex_0e.Thm_GlobalTheory_CompanionTheory_LineChainProof_src_cont
import Theorems.hex_8a.hex_5a.Thm_GlobalTheory_CompanionTheory_LineChainProof_hasDerivAt_wt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t) {T : ℝ} (hT : 0 ≤ T) :
    wt R u T - wt R u 0 = ∫ t in (0 : ℝ)..T, (2 * (z.re + R) * wt R u t + src R u g t) := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hT] at ht
    exact hasDerivAt_wt R (hd t ht.1)
  · exact ((continuous_const.mul (wt_cont R hu)).add (src_cont R hu hg)).intervalIntegrable _ _
end GlobalTheory.CompanionTheory.LineChainProof
