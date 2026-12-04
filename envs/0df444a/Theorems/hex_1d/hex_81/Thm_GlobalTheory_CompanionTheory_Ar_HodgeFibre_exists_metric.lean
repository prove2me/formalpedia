-- Prove2me | Theorems.hex_1d.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_HodgeFibre_exists_metric
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeFibre.exists_metric
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:48:03.992617+00:00
-- url     : https://prove2.me/theorems/1d814cb1-cf8b-5ab1-a636-18222f1063b1
-- title:
--   Hodge Fibre: exists metric
-- statement:
--   The Hodge Fibre construction uses the exists metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalHermitianFibre.lean#L54-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalHermitianFibre.lean#L54-L80

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_51.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExists
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_4f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalHermitianFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeFibre
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexAt NumberField.ComplexEmbedding
variable {F W : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
variable {L : Type} [Field L] [NumberField L] {V : Type} [AddCommGroup V] [Module (𝓞 L) V]

theorem GlobalTheory.CompanionTheory.Ar.HodgeFibre.exists_metric [Module.Finite (𝓞 L) V] [Module.Projective (𝓞 L) V]
    (W : (L →+* ℂ) → Type) [∀ σ, AddCommGroup (W σ)] [∀ σ, Module ℂ (W σ)]
    (e : ∀ σ, Fibre σ V ≃ₗ[ℂ] W σ) (h : ∀ σ, W σ →ₗ⋆[ℂ] W σ →ₗ[ℂ] ℂ)
    (hh : ∀ σ v w, h σ w v = starRingEnd ℂ (h σ v w)) (hp : ∀ σ v, v ≠ 0 → 0 < (h σ v v).re)
    (hc : ∀ σ (x y : V), h (conjugate σ) (e _ ((1 : ComplexAt (conjugate σ)) ⊗ₜ x)) (e _ ((1 : ComplexAt (conjugate σ)) ⊗ₜ y)) =
      starRingEnd ℂ (h σ (e σ ((1 : ComplexAt σ) ⊗ₜ x)) (e σ ((1 : ComplexAt σ) ⊗ₜ y)))) :
    ∃ m : HermitianMetric L V, ∀ σ (x y : V), (m.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] y) =
      h σ (e σ ((1 : ComplexAt σ) ⊗ₜ x)) (e σ ((1 : ComplexAt σ) ⊗ₜ y)) := by sorry
