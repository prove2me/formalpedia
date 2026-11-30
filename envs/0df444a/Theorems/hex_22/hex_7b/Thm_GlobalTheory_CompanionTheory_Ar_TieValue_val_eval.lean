-- Prove2me | Theorems.hex_22.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_eval
-- name    : GlobalTheory.CompanionTheory.Ar.TieValue.val_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:18:21.59817+00:00
-- url     : https://prove2.me/theorems/227b2fec-84e5-43ba-acb2-8267f88964e8
-- title:
--   Tie Value: val eval
-- statement:
--   The Tie Value construction uses the val eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtIffValueAt.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtIffValueAt.lean#L46-L55

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieValue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.TieValue.val_eval (h : genPt ξ ⤳ centre z) {σ : Type} {u : σ → Ω} {e : σ → ℂ}
    (hu : ∀ p, ValAt ξ z (u p) (e p)) (G : MvPolynomial σ ℤ) :
    ValAt ξ z (MvPolynomial.eval₂ (Int.castRingHom Ω) u G)
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) e G) := by sorry
