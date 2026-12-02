-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.pieceDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:31:08.678826+00:00
-- url     : https://prove2.me/submissions/cfc5d477-1034-4c6b-aa49-09621c135670

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_86.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralUniqueEmbeddingStatement
import Definitions.hex_32.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstantStatement
import Definitions.hex_f0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetricStatement
import Definitions.hex_de.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumOverEmbeddingsUnitInvarianceStatement
import Definitions.hex_57.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsConjInvariant
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PieceDegreeOfIntersectionAndResolution
import Theorems.hex_53.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Giv_fsOfDegree_a
import Theorems.hex_a8.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isSmoothHerm_fsOfDegree
import Theorems.hex_fc.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isConjInvariantH_fsOfDegree
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_51.hex_bb.Thm_GlobalTheory_T_points_integral_independent_of_metric
import Theorems.hex_37.hex_b3.Thm_GlobalTheory_T_points_integral_unique_embedding
import Theorems.hex_24.hex_2c.Thm_GlobalTheory_T_sum_over_embeddings_unit_invariance
import Theorems.hex_4e.hex_90.Thm_GlobalTheory_T_unit_log_orthogonal_weight_constant
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ArithIntersectionSystemStatement → ResExistsStatement → PtsIntegrableStatement →
    GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegree.Statement := by
  intro hAr hRes hPts K _ ι _ Ω _ F _ _ _ y D L sg sg' har hbir hsm hone
  have hsm₀ : ∀ j, IsSmoothHerm (fsOfDegree (L j)) := fun j => isSmoothHerm_fsOfDegree _
  have hcj₀ : ∀ j, IsConjInvariantH (fsOfDegree (L j)) := fun j => isConjInvariantH_fsOfDegree _
  have hind : ∀ s : F →+* ℂ,
      ptsIntegral (mCoordIdeal y) (pot L) ({z | LiesOver y s z}.indicator fun _ => (1 : ℝ)) =
        ptsIntegral (mCoordIdeal y) (pot fun j => fsOfDegree (L j))
          ({z | LiesOver y s z}.indicator fun _ => (1 : ℝ)) := fun s =>
    GlobalTheory.T.points_integral_independent_of_metric hAr hPts K ι Ω F y D L (fun j => fsOfDegree (L j)) s har hsm hsm₀
      (fun j => (fsOfDegree_a (L j)).symm) hone
  rw [hind sg, hind sg']
  exact GlobalTheory.T.unit_log_orthogonal_weight_constant F
    (fun s => ptsIntegral (mCoordIdeal y) (pot fun j => fsOfDegree (L j))
      ({z | LiesOver y s z}.indicator fun _ => (1 : ℝ)))
    (fun s => GlobalTheory.T.points_integral_unique_embedding hRes K ι Ω F y D _ s har hsm₀ hcj₀ hone)
    (fun θ => GlobalTheory.T.sum_over_embeddings_unit_invariance hAr hPts K ι Ω F y D _ θ har hbir hsm₀ hone) sg sg'
end GlobalTheory.CompanionTheory.Ar.Giv
