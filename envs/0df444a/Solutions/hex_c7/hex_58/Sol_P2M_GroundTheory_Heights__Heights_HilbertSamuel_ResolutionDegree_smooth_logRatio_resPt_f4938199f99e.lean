-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_smooth_logRatio_resPt_f4938199f99e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:12:44.511696+00:00
-- url     : https://prove2.me/submissions/a2ba16f3-dbb8-4f21-9373-e6d65068472c

import Mathlib
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_cf.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionDegree
import Theorems.hex_e8.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resLift_contDiffOn_3f210ab6ad99
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_3a.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_ne_zero_of_mcPts
import Theorems.hex_8f.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbamix_logRatio_deg
import Theorems.hex_f5.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbamix_smooth_logRatio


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
theorem _root_.solution (d : HSMDatum D Ω κ) {m₀ m₁ : ConeMetric ℂ (Ix κ)}
    (h₀ : IsSmoothMetric m₀) (h₁ : IsSmoothMetric m₁) :
    d.R.A.Smooth (fun y => logRatio m₀ m₁ (resPt d y)) := fun j => by
  refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
  refine ⟨(d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' d.R.U ((d.R.A.chart j).symm y),
    (d.R.A.chart j).isOpen_inter_preimage_symm (d.R.isOpen_U _), ⟨hy.1, d.R.mem_U _⟩, ?_⟩
  have hsm : ContDiffOn ℝ ∞
      (fun y' => logRatio m₀ m₁ (d.R.lift ((d.R.A.chart j).symm y) ((d.R.A.chart j).symm y')))
      ((d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' d.R.U ((d.R.A.chart j).symm y)) :=
    (gbamix_smooth_logRatio h₀ h₁).comp (resLift_contDiffOn d _ j)
      fun y' hy' => gaamix_ne_zero_of_mcPts (d.R.mem _ _ hy'.2)
  refine (hsm.mono Set.inter_subset_right).congr fun y' hy' => ?_
  obtain ⟨c, hc, hcy⟩ := d.R.compat ((d.R.A.chart j).symm y') ((d.R.A.chart j).symm y)
    ((d.R.A.chart j).symm y') ⟨d.R.mem_U _, hy'.2.2⟩
  change logRatio m₀ m₁ (d.R.lift ((d.R.A.chart j).symm y') ((d.R.A.chart j).symm y')) = _
  rw [hcy, gbamix_logRatio_deg c _ hc]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
