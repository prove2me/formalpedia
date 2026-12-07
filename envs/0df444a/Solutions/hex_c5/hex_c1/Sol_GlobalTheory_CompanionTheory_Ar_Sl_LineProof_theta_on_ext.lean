-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.LineProof.theta_on_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:47.908742+00:00
-- url     : https://prove2.me/submissions/cfbc9362-e797-4816-8690-4e5ddfa8013e

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaSectionsBoundedStatement
import Definitions.hex_ae.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IteratedDerivBoundGaussianGrowthStatement
import Definitions.hex_9a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterionStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_bc.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtensionStatement
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_43.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasisStatement
import Definitions.hex_fe.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBoundStatement
import Definitions.hex_ef.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMeanStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_b8.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineOfKeyDegree
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_LineProof_fn_ne_zero
import Theorems.hex_4d.hex_a3.Thm_GlobalTheory_T_section_sup_norm_field_extension
import Theorems.hex_72.hex_53.Thm_GlobalTheory_T_theta_function_archimedean_frame
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.LineProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.Sl.LineProof
theorem _root_.solution {H : Host E} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (D : PPData H L) (D' : PPData H L') (e : D.Ext D') (th : Out.H0 D.t.PP.L 1) {Φ : ℝ} (hth : D.HasTheta th Φ)
    (hg : D'.g = D.g) (σ' : L' →+* ℂ) (a' : D'.Frame σ') : ∃ θ, a'.IsTheta 1 θ ∧ θ ≠ 0 := by
  obtain ⟨s', -, hs'⟩ := GlobalTheory.T.section_sup_norm_field_extension E H L D L' D' e 1 th
  obtain ⟨-, hall⟩ := GlobalTheory.T.theta_function_archimedean_frame E H L' D' σ'
  obtain ⟨h1, h2, -⟩ := hall a'
  obtain ⟨θ, hθ, -⟩ := h1 1 s'
  obtain ⟨a, -, -, hiff⟩ := hs' σ' a'
  exact ⟨θ, h2 1 s' θ hθ, fn_ne_zero D th hth _ hg a θ ((hiff θ).2 hθ)⟩
end GlobalTheory.CompanionTheory.Ar.Sl.LineProof
