-- Prove2me | Theorems.hex_19.hex_17.Thm_ModelDimension_OrbitMargin_stokes_of_statements
-- name    : ModelDimension.OrbitMargin.stokes_of_statements
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:49:07.300597+00:00
-- url     : https://prove2.me/theorems/1917c8be-6149-519b-88d1-a8f7d5ed2184
-- title:
--   Orbit Margin: stokes of statements
-- statement:
--   The Orbit Margin construction uses the stokes of statements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AbelianCmStokesIdentity.lean#L83-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AbelianCmStokesIdentity.lean#L83-L112

import Mathlib
import Definitions.hex_f7.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBaseDegreeSettingStrict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_1d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimit
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTp
import Definitions.hex_a8.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitT
import Definitions.hex_72.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitEps
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpIntegrandLimit
import Definitions.hex_9e.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryPtsNull
import Definitions.hex_e9.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRegAboveWeight
import Definitions.hex_87.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBdPtsNull
import Definitions.hex_a6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PParamImageNull
import Definitions.hex_85.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PDivisorPreimageNull
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsBddConv
import Definitions.hex_3b.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsMonoSemipos
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_70.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegGeomDeg
import Definitions.hex_02.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIsomInvariance
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_3d.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsIntegrable
import Definitions.hex_4a.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
import Definitions.hex_d7.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PtsIntegrable
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_0f.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNMixedExpand
import Definitions.hex_ce.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNVbInt
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Definitions.hex_b9.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVbTrunc
import Definitions.hex_73.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVbTail
import Definitions.hex_b4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarChartSemipos
import Definitions.hex_92.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSemipos
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
import Definitions.hex_d0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelLogIntegrable
import Definitions.hex_0c.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryNull
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_5d.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartMargin
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
import Definitions.hex_91.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChartStatement
import Definitions.hex_45.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHoldsStatement
import Definitions.hex_e0.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartMargin
import Definitions.hex_17.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi
import Definitions.hex_74.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLeviLocal
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
import Definitions.hex_ce.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjHoloLocal
import Definitions.hex_85.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicInverse
import Definitions.hex_a6.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicJacobianNeZero
import Definitions.hex_47.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHolomorphicKernelFibre
import Definitions.hex_e2.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCriticalFlatNotInjective
import Definitions.hex_56.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelPointsIntegrableStatementHoldsStatement
import Definitions.hex_12.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolutionStatement
import Definitions.hex_98.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHoldsStatement
import Definitions.hex_ae.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHoldsStatement
import Definitions.hex_72.hex_66.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AbelianCmStokesIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
noncomputable section
open ModelDimension ModelDimension.OrbitMargin

theorem ModelDimension.OrbitMargin.stokes_of_statements (hOrb : LocalOrbitChart.Statement)
    (hLevi : GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg.Statement) (hMar : APrimeChartMargin.Statement)
    (hMPI : ModelPtsIntegrable.Statement) (hMix : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → TopNMixedLimit.Statement)
    (hVb : StokesLimitTVb.Statement) (hMuL : MuMeasureLimit.Statement) : PB.Inputs → Prov.An → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → Flat.GagaSections → GlobalTheory.Published.SemiAbelianHomExtension → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (B₁ : ℕ) (U : ((Σ k, J k) → ℂ) → ℝ), IsFullIntersectionSystem II → admitted Xo l c Y Or B₁ → Or.𝔐.IsCuspWeight Or.sm U → ∀ [DecidableEq (CMType H)] (O Lt : Type) [CommRing O] [AddCommGroup Lt] [Module O Lt] (X : ComponentSetting Dc O Lt), X.H = Hd → (∀ z ∈ Dc.Xo, X.Cd.cuspWeight z = U z) → CuspBundlePos X → ∀ B : ℕ, 4 * Dc.f + 2 ≤ B → ArLimExists X.H X.S B → Top.StokesAt X B := by sorry
