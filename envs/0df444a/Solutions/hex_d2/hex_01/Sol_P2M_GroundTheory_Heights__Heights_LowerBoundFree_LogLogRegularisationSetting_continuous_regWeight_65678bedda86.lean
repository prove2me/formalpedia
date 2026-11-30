-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_continuous_regWeight_65678bedda86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:50.590278+00:00
-- url     : https://prove2.me/submissions/7bd7a893-037e-403a-bf11-d3e67bf8f863

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_f3.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_exists_margin_d7498302d171
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace LogLogRegularisationSetting
theorem _root_.solution {A : HermLine ι} (S : LogLogRegularisationSetting M Xo A) (hS : S.IsTied) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (S.regWeight t) := by
  obtain ⟨δ, hδ, hmarg⟩ := S.R.toPotentialCharts.exists_margin
  have hδ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => ht.2
  filter_upwards [self_mem_nhdsWithin, hδ', hS.compare] with t ht htδ hcmp
  have ht' : 0 < t := ht
  have hε : 0 < S.e1 t := lt_of_lt_of_le ht' (S.e1_ge t ht')
  have hball : ∀ j, ∀ x ∈ closure (S.R.mid j), closedBall (S.R.chart j x) t ⊆ (S.R.chart j).target :=
    fun j x hx => ((closedBall_subset_closedBall htδ.le).trans
      (closedBall_subset_cthickening (mem_image_of_mem _ hx) δ)).trans (hmarg j)
  exact continuous_of_atlasSmooth (GroundTheory.Heights₂.Heights.Regular.GlueRegularised.proof M.Xc d M.atlas S.R S.ρ
    S.η S.Cη (S.K t) t (S.e1 t) S.cutoff ht' hε hball hcmp).1
end LogLogRegularisationSetting
end GroundTheory.Heights₂.Heights.LowerBoundFree
