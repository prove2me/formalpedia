-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_stokes_compact_support_38bb40224c06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:10.879639+00:00
-- url     : https://prove2.me/submissions/3ae81354-a4da-4ca0-baba-62b4afcfc0be

import Mathlib
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
import Theorems.hex_98.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_integralWith_cons_sum_70630cb3bd6d
import Theorems.hex_d9.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_stokes_chart_833b94531dfd
import Theorems.hex_04.hex_0b.Thm_ReciprocityTheory_AnForm_M_st_smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff Manifold
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
theorem _root_.solution [T2Space X] (A : FinHolAtlas (e + 1) X) (χ : ChartPartition A)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (w : X → ℝ) (hw : A.Smooth w)
    (hwc : HasCompactSupport w) :
    integralWith A χ (Fin.cons (LocPot.ofFun w) Φ) (fun _ => 1) = 0 := by
  have hsum : (fun x => ∑ j, χ.χ j x * w x) = w := by
    funext x; rw [← Finset.sum_mul, χ.sum_eq_one, one_mul]
  have hL := integralWith_cons_sum A χ Φ hΦ Finset.univ (fun j x => χ.χ j x * w x)
    (fun j => st_smooth_mul A (χ.smooth j) hw) hwc.isCompact (fun j => tsupport_mul_subset_right)
  rw [hsum] at hL
  rw [hL]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact stokes_chart A χ Φ hΦ j _ (st_smooth_mul A (χ.smooth j) hw)
    (hwc.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
    (tsupport_mul_subset_left.trans (χ.tsupport_subset j))
end GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
