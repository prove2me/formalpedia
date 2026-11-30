-- Prove2me | Theorems.hex_3e.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_span_trace
-- name    : GlobalTheory.CompanionTheory.Ar.AddBlock.span_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:16:53.457639+00:00
-- url     : https://prove2.me/theorems/3e4ff581-a885-45ca-8ad3-961813833e33
-- title:
--   Add Block: span trace
-- statement:
--   The Add Block construction uses the span trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L193-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L193-L202

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
variable {U hξ s i}

theorem GlobalTheory.CompanionTheory.Ar.AddBlock.span_trace [Finite κ'] (hU : IsAffineOpen U) (hcl : ∀ q ∈ U, genPt ξ ⤳ q)
    (hs : ∀ p : Cpt ξ, ∃ j, InChart ξ s j p) : Ideal.span (trace U hξ s) = ⊤ := by sorry
