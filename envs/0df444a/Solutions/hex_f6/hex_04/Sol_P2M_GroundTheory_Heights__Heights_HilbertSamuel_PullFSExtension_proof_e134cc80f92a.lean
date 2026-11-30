-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_proof_e134cc80f92a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:04.139166+00:00
-- url     : https://prove2.me/submissions/e7e80d52-3882-4714-b4f2-7b8bc9ae3d72

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
import Theorems.hex_1f.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_comp_clm_a59965674f2b
import Theorems.hex_2b.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_congr_10ad92c8c0f9
import Theorems.hex_78.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_normSqE_a4ac01339e0a
import Theorems.hex_26.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc
import Theorems.hex_49.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_of_ge_8a6f4272d9a9
import Theorems.hex_52.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isSmoothMetric_metric_a97bf7a6e899
import Theorems.hex_aa.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isConjInvariant_metric_13cf7fd4d204
import Theorems.hex_a4.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_pr_ne_zero_51a8b37f0040
import Theorems.hex_d9.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_exists_ratio_lb_8764077833b1
import Theorems.hex_9e.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_leviForm_log_fs_nonneg_4c974b17d733
import Theorems.hex_f9.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_log_fs_eq_ac18298d50c2
import Theorems.hex_e6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_normSqE_pos_5cb9d9b38f7b
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open PullFSExtension
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PullFSExtension
theorem _root_.solution (hBP : ProjFrameBasePtFree.Statement) : PullFSExtension.Statement := by
  intro D Ω _ _ κ _ x e hfr
  obtain ⟨δ, hδ, hlb⟩ := exists_ratio_lb hBP hfr
  have hsm := isSmoothMetric_metric e hδ
  refine ⟨metric e δ, hsm, isConjInvariant_metric e δ, ⟨?_, ?_⟩, ?_⟩
  · refine hsm.mono fun z hz => ?_
    obtain ⟨i, hi⟩ := hz ()
    exact fun h0 => hi (congrFun h0 _)
  · intro z hz w _
    have hzp : z ∈ pts (coordIdeal ℤ x) :=
      ⟨fun h0 => by obtain ⟨i, hi⟩ := hz.1 (); exact hi (congrFun h0 _), hz.2⟩
    have hpz := pr_ne_zero hBP hfr hzp
    have hev : (fun y => Real.log ((HermLine.ofCone (metric e δ)).h y)) =ᶠ[𝓝 z]
        fun y => Real.log ((fsMetric (Fin (D + 1))).ρ (pr e y)) := by
      have hr : ∀ᶠ y in 𝓝 z, δ / 2 < ratio e y :=
        (contDiffAt_ratio e hzp.1 (n := 0)).continuousAt.eventually
          (lt_mem_nhds (by linarith [hlb z hzp]))
      filter_upwards [hr, isOpen_ne.mem_nhds hzp.1] with y hy hy0
      change Real.log ((metric e δ).ρ y) = _
      rw [metric_of_ge e hδ hy0 hy.le, congrFun log_fs_eq (pr e y),
        Real.log_sqrt (by rw [normSqE_eq]; positivity)]
      ring
    have hφ : ContDiffAt ℝ 2 (fun u => Real.log ((fsMetric (Fin (D + 1))).ρ u)) (pr e z) := by
      rw [log_fs_eq]
      exact contDiffAt_const.mul (contDiff_normSqE.contDiffAt.log (normSqE_pos hpz).ne')
    have key := leviForm_comp_clm (pr e) (fun u => Real.log ((fsMetric (Fin (D + 1))).ρ u)) z w hφ
    beta_reduce at key
    rw [leviForm_congr hev w, key]
    exact leviForm_log_fs_nonneg hpz (pr e w)
  · intro z hz
    rw [metric_of_ge e hδ hz.1 (by linarith [hlb z hz]), normSqE_eq]
    rfl
end PullFSExtension
end GroundTheory.Heights₂.Heights.HilbertSamuel
