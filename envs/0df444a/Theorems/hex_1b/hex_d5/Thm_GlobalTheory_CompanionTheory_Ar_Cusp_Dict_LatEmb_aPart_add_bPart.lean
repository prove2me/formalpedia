-- Prove2me | Theorems.hex_1b.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_LatEmb_aPart_add_bPart
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb.aPart_add_bPart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:30:37.168899+00:00
-- url     : https://prove2.me/theorems/1bd5549f-0d07-5e7a-8e84-db1028103c17
-- title:
--   Lat Emb: a Part add b Part
-- statement:
--   The Lat Emb construction uses the a Part add b Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameDeterminesLattice.lean#L96-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameDeterminesLattice.lean#L96-L105

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_98.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ}
open GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb
variable (C : LatEmb F)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb.aPart_add_bPart {A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ}
    (hu : ∀ τ, (A τ)ᴴ * C.sgr τ * A τ = sgI j j') (y : Ψ → Fin (j + j') → ℂ) (τ : Ψ) :
    C.aPart A y τ + C.bPart A y τ = y τ := by sorry
