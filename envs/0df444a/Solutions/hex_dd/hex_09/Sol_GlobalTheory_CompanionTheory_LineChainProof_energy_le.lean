-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.energy_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:17:32.806581+00:00
-- url     : https://prove2.me/submissions/e1971be2-4ed4-4e01-bb4f-f6925a3f58a9

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_3c.hex_31.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_cont
import Theorems.hex_8b.hex_0e.Thm_GlobalTheory_CompanionTheory_LineChainProof_src_cont
import Theorems.hex_1d.hex_9f.Thm_GlobalTheory_CompanionTheory_LineChainProof_abs_src_le
import Theorems.hex_dc.hex_dc.Thm_GlobalTheory_CompanionTheory_LineChainProof_energy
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
theorem _root_.solution (hae : z.re + R = a) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t) {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c) :
    wt R u T - wt R u 0 ≤
      (2 * a + c) * (∫ t in (0 : ℝ)..T, wt R u t) + (∫ t in (0 : ℝ)..T, wt R g t) / c := by
  have cu := wt_cont R hu
  have cg := wt_cont R hg
  rw [energy hu hg hd hT, hae]
  have e : (2 * a + c) * (∫ t in (0 : ℝ)..T, wt R u t) + (∫ t in (0 : ℝ)..T, wt R g t) / c =
      ∫ t in (0 : ℝ)..T, ((2 * a + c) * wt R u t + wt R g t / c) := by
    have i1 : IntervalIntegrable (fun t => (2 * a + c) * wt R u t) volume 0 T :=
      (continuous_const.mul cu).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => wt R g t / c) volume 0 T :=
      (cg.div_const c).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
  rw [e]
  refine intervalIntegral.integral_mono_on hT
    (((continuous_const.mul cu).add (src_cont R hu hg)).intervalIntegrable _ _)
    (((continuous_const.mul cu).add (cg.div_const c)).intervalIntegrable _ _) fun t _ => ?_
  have h1 := abs_src_le R u g t hc
  have h2 := le_abs_self (src R u g t)
  have e2 : (2 * a + c) * wt R u t = 2 * a * wt R u t + c * wt R u t := by ring
  rw [e2]; linarith
end GlobalTheory.CompanionTheory.LineChainProof
