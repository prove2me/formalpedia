-- Prove2me | Theorems.hex_04.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FlatFirstTheorem_tauIn_rt_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FlatFirstTheorem.tauIn_rt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:30:02.553725+00:00
-- url     : https://prove2.me/theorems/04928d74-122b-5d0c-850f-8cf49f97bcaf
-- title:
--   Flat First Theorem: tau In rt eq
-- statement:
--   The Flat First Theorem construction uses the tau In rt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatFirstFromResolutionAndGaga.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatFirstFromResolutionAndGaga.lean#L28-L32

import Mathlib
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_3b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionAnalyticNormStatement
import Definitions.hex_bf.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InfNormConjugateInvariantStatement
import Definitions.hex_f1.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitAnalyticFunctionStatement
import Definitions.hex_53.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FamilyUniformisationOfAbelianSchemeLaws
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_0e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrame
import Definitions.hex_ed.hex_1a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZero
import Definitions.hex_00.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatFirstFromResolutionAndGaga
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FlatFirstTheorem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Flat.FlatFirstTheorem.tauIn_rt_eq (τ : E →+* ℂ) (σ : c.F →+* ℂ) :
    σ (tauIn c τ H.rt) = H.rt0 ∨ σ (tauIn c τ H.rt) = -H.rt0 := by sorry
