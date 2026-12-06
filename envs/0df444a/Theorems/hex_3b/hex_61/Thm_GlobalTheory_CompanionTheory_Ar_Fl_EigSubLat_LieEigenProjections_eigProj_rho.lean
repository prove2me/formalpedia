-- Prove2me | Theorems.hex_3b.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Fl_EigSubLat_LieEigenProjections_eigProj_rho
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections.eigProj_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:35.405493+00:00
-- url     : https://prove2.me/theorems/3b615ebe-215c-56a6-a546-f7457784735a
-- title:
--   Lie Eigen Projections: eig Proj rho
-- statement:
--   The Lie Eigen Projections construction uses the eig Proj rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean#L22-L29

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_60.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNormStatement
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenLocalBasisLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat
open GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections
variable {E K U : Type} [Field E] [NumberField E] [Field K] [AddCommGroup U] [Module K U]

theorem GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections.eigProj_rho (ρ : 𝓞 E →+* Module.End K U) (σ : E →+* K) (a : 𝓞 E) (u : U) :
    HT.eigProj ρ σ (ρ a u) = σ (a : E) • HT.eigProj ρ σ u := by sorry
