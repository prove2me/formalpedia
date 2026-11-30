-- Prove2me | Theorems.hex_1e.hex_f3.Thm_GlobalTheory_TauTwist_GtRel_isAdd
-- name    : GlobalTheory.TauTwist.GtRel.isAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:42:35.738315+00:00
-- url     : https://prove2.me/theorems/1ef34485-e18b-548c-9731-3e06e9ae1d2f
-- title:
--   Gt Rel: is Add
-- statement:
--   The Gt Rel construction uses the is Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QkRelQkScaleEquiv.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QkRelQkScaleEquiv.lean#L92-L100

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {ψ : PsiFam D} {hψ : ∀ χ, (ψ χ).IsGen}
  {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
open GlobalTheory.TauTwist.GtRel
variable {g g₁ g₂ g₃ : GtPtF D F} {g' g₁' g₂' g₃' : GtPtF (withPsi D ψ hψ) F} {a a₁ a₂ a₃ : D.X → Fˣ}

theorem GlobalTheory.TauTwist.GtRel.isAdd (h₁ : GtRel g₁ g₁' a₁) (h₂ : GtRel g₂ g₂' a₂) (h₃ : GtRel g₃ g₃' a₃) (ha : ∀ χ, a₃ χ = a₁ χ * a₂ χ)
    (h : g₁.IsAdd g₂ g₃) : g₁'.IsAdd g₂' g₃' := by sorry
