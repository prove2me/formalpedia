-- Prove2me | solution 1 for LevelTowerAlt.Conj.eventually_margin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:01.204329+00:00
-- url     : https://prove2.me/submissions/e74eaa05-45ce-4ff1-8797-af3bb665a704

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_37.hex_7e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedSettingSymmetricCharts
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Conj
open MeasureTheory Metric
open ReciprocityTheory.AnForm.A (Mollifier molli regMax)
open GroundTheory.Heights₂.Heights.Regular
namespace LevelTowerAlt.Conj
theorem _root_.solution {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {A : ReciprocityTheory.AnForm.M.FinHolAtlas n X} (P : PotentialCharts A) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ P.mid j, closedBall (P.chart j x) t ⊆ (P.chart j).target := by
  rw [Filter.eventually_all]
  intro j
  have hK : IsCompact ((P.chart j) '' closure (P.mid j)) :=
    isClosed_closure.isCompact.image_of_continuousOn ((P.chart j).continuousOn.mono (P.closure_mid j))
  have hsub : (P.chart j) '' closure (P.mid j) ⊆ (P.chart j).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (P.chart j).map_source (P.closure_mid j hx)
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open (P.chart j).open_target hsub
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht x hx
  exact (closedBall_subset_cthickening (Set.mem_image_of_mem _ (subset_closure hx)) t).trans
    ((cthickening_mono ht.2.le _).trans hδs)
end LevelTowerAlt.Conj
