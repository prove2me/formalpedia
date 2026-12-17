-- Prove2me | Theorems.hex_2a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_arch_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.OS.arch_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:50:22.441469+00:00
-- url     : https://prove2.me/theorems/2af8205b-06de-590f-bc53-2148d6ea4672
-- title:
--   OS: arch bounds
-- statement:
--   The OS construction uses the arch bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemPtsOverOfMemMcPts.lean#L365-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemPtsOverOfMemMcPts.lean#L365-L478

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
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
import Definitions.hex_08.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SupMetricCombinationBoundStatement
import Definitions.hex_a8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentNormConstantModelsStatement
import Definitions.hex_24.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformLawsRootModelBoundStatement
import Definitions.hex_70.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFormValuationEmbeddingStatement
import Definitions.hex_f8.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormOffVarietyMulStatement
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_f7.hex_a9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_ea.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspLatticeMulComponentSectionStatement
import Definitions.hex_7b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointValuesInValueSetStatement
import Definitions.hex_ac.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelLawsSectionVolumeBoundStatement
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_96.Thm_Formalism_ELL_FormalGroupPointsTorsion_dom
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_06.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_dom
import Theorems.hex_87.hex_6e.Thm_GlobalTheory_LN_LocalFrames_IsPull_lin
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_Published_GoodChernNumbers_line
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.OS
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Rec.OS.arch_bounds (hG : Top.Given) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (h : GenFrEx Xo c)
    (e : Comp Xo c → Rul Xo c) (W : HSp D) (dict : ∀ σ : c.F →+* ℂ, GA D W → Σ k, Frame ((U σ).X k).Ψ D.R.r)
    (hL : CompLaws U h e) (hLv : abelian₂.LevelLaws U W dict) (hFV : FinVol W)
    {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) (SS : Finset ℕ)
    (RM : Top.RootModel (CMType H) (Dw.p + Dw.q))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys)
    (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (Z : Comp Xo c) (Rd : Reading Fr h Z)
    (a₁ aτ : WZ D.host.E) (w : CMType H → ℤ) (F : FlatSec U (xiR D) (e Z) (flatZ H w))
    (τ : Rul Xo c) (n : ℕ) (ω : Fin n → Rul Xo c) (n₁ nτ nσ : Option (RootIx Dw) → ℤ)
    (Λ : ℝ) (G : Small.GenModel RM Λ) (ei : G.I ≃ Fin n) (A P R₀ : ℝ)
    (rh : ∀ σ k, Frame ((U σ).X k).Ψ D.R.r → ℝ)
    (hn₁ : ∀ j, (n₁ j : ℝ) = RM.coef (towerWt Dw a₁) 0 j)
    (hnτ : ∀ j, (nτ j : ℝ) = RM.coef (towerWt Dw aτ) 0 j)
    (hnσ : ∀ j, (nσ j : ℝ) = RM.coef (towerWt Dw (flatZ H w)) 0 j)
    (hτsec : τ ∈ secZ Xo c aτ) (hOnto : OntoZ U h e a₁ Z)
    (hspanF : Submodule.span c.F (Set.range ω) = cuspOn U h a₁ Z)
    (hGw : ∀ j, G.w j = Fr.rd (ω (ei j)) * ∏ r', Or.e r' ^ (-n₁ (some r')))
    (hmet : ∀ (σ : c.F →+* ℂ) (lin : Rul Xo c →ₛₗ[σ] ℂ) (as : Fin n → ℂ),
      ‖∑ j, as j * lin (ω j)‖ ^ 2 ≤
        (∑ j, ∑ j', as j * starRingEnd ℂ (as j') * ipOn U W dict (xiR D) a₁ (e Z) σ (ω j) (ω j')).re *
          G.L.h (fun y => lin (ω (ei y.2))) ^ 2)
    (harch : ∀ σ, GoodEmb c σ → ∀ k, Over (U σ) (e Z) k → ∃ (x0 : Frame ((U σ).X k).Ψ D.R.r)
      (FF : Set (ReciprocityTheory.L2DbarEstimates.V (nd ((U σ).X k)))), IsOrth ((U σ).X k) x0 ∧ IsFundSet ((U σ).X k) x0 FF ∧
      ∀ y ∈ ((U σ).X k).dom, ThA.BergLB ((U σ).X k) x0 FF (laZ (U σ) a₁ k) y (Real.exp (-(A + 3 * rh σ k y))) ∧
        lieFacZ Dw (xiR D) aτ * ((U σ).X k).pnorm (laZ (U σ) aτ k) (rdU (U σ) τ k) y ≤
          Real.exp (4 * (2 * P - rh σ k y) + R₀)) :
    ∃ u : MRing RM.ι, Small.IsFormOff (mCoordIdeal RM.y) u ∧ ∀ (σ : c.F →+* ℂ), ∀ z ∈ mcPts (mCoordIdeal RM.y),
      (∀ t : c.F, Small.HasVal RM.y 0 (Or.𝔐.cst t) z (σ t)) → MvPolynomial.aeval z u ≠ 0 →
      ∃ ρz : ℝ,
        (∀ v : G.I → ℂ, (∀ i, Small.HasVal RM.y (Top.combLine (RM.line 1) n₁).a (G.w i) z (v i)) →
          v ≠ 0 ∧ Real.exp (-(A + 3 * ρz) / 2) * ∏ r', (Or.sing r').h z ^ n₁ (some r') ≤ G.L.h fun x => v x.2) ∧
        Small.ValLe RM.y (Top.combLine (RM.line 1) nτ).a (Fr.rd τ * ∏ r', Or.e r' ^ (-nτ (some r'))) z
          (Real.exp (4 * (2 * P - ρz) + R₀) * ∏ r', (Or.sing r').h z ^ nτ (some r')) ∧
        Small.ValLe RM.y (Top.combLine (RM.line 1) nσ).a (Fr.rd F.s * ∏ r', Or.e r' ^ (-nσ (some r'))) z
          (Real.exp (Real.log (F.cInf σ)) * ∏ r', (Or.sing r').h z ^ nσ (some r')) := by sorry
