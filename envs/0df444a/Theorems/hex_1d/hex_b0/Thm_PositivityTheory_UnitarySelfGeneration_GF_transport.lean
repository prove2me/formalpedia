-- Prove2me | Theorems.hex_1d.hex_b0.Thm_PositivityTheory_UnitarySelfGeneration_GF_transport
-- name    : PositivityTheory.UnitarySelfGeneration.GF.transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:44:26.376495+00:00
-- url     : https://prove2.me/theorems/1db0b32e-b64a-53d4-ac11-8430fe1ab74c
-- title:
--   GF: transport
-- statement:
--   The GF construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LeadMinorSmulOne.lean#L284-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LeadMinorSmulOne.lean#L284-L311

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_8f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmE
import Definitions.hex_c8.hex_b2.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_LowerWeightVolume
import Definitions.hex_1d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCellMongeAmpereDensityConstant
import Definitions.hex_0d.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereSingularTotalMassDegree
import Definitions.hex_25.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralParametrizedCover
import Definitions.hex_a0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCell
import Definitions.hex_c0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityDiagonalLevi
import Definitions.hex_92.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountEqFactorialDegree
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_bd.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductMapIff
import Definitions.hex_51.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExists
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Definitions.hex_24.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricChangeOfFrame
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_be.hex_a2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LeadMinorSmulOne
import Theorems.hex_98.hex_7c.Thm_GlobalTheory_ArcTransport_transport
import Theorems.hex_29.hex_05.Thm_GlobalTheory_OneBasis_ShortSum_transport
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_SecMove_transport
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT Formalism.L2.LamCM
open scoped Matrix ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}

theorem PositivityTheory.UnitarySelfGeneration.GF.transport {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
    {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y₁ : (Σ k, J k) → Ω}
    (𝔐 : GlobalTheory.CompanionTheory.Ar.HodgeCpt Y S y₁) (z : Sp ℂ ⟶ 𝔐.X) (y : FrPt Xo c (CAt σ))
    (hz : z ≫ 𝔐.f = GlobalTheory.CompanionTheory.Ar.Small.ptY Y y) (τ : E →+* ℂ) {n : ℕ} (ιx : Fin n → Fin (Dw.mult τ))
    (b : Fin n → 𝔐.Li)
    (hb : ∀ i, ∃ v : GlobalTheory.CompanionTheory.Ar.epsAt z ⟶ 𝔐.t.G, 𝔐.M.ValAt z (b i) v ∧
      v.left ≫ 𝔐.m.φ = GlobalTheory.CompanionTheory.Ar.Small.tanY Y y τ (ιx i))
    (Γ : Matrix (Fin n) (Fin n) ℂ) (hΓ : 𝔐.M.GramAt 𝔐.t.PP.L z b Γ) :
    ∃ (z' : Sp ℂ ⟶ Xo.X) (v : Fin n → (GlobalTheory.CompanionTheory.Ar.epsAt z' ⟶ Xo.univ.t.G)), z' = y.x ∧
      (∀ i, (v i).left = y.u τ (ιx i)) ∧
      ∀ p q, GlobalTheory.CompanionTheory.Ar.HodgeIP Xo.univ.t.G Xo.univ.t.PP.L z' (v p) (v q) (Γ p q) := by sorry
