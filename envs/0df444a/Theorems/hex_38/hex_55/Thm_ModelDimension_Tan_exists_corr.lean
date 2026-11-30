-- Prove2me | Theorems.hex_38.hex_55.Thm_ModelDimension_Tan_exists_corr
-- name    : ModelDimension.Tan.exists_corr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:28:35.607515+00:00
-- url     : https://prove2.me/theorems/3855d5ec-9719-5dda-9e80-f1babe032d29
-- title:
--   Tan: exists corr
-- statement:
--   The Tan construction uses the exists corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L61-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L61-L92

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {S₁ S₂ S₃ : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G₃ : Over S₃} [GrpObj G₁] [GrpObj G₂] [GrpObj G₃]
  {O : Type} {a₁ : O → (G₁ ⟶ G₁)} {a₂ : O → (G₂ ⟶ G₂)} {a₃ : O → (G₃ ⟶ G₃)}
  {x₁ : Spec (CommRingCat.of R) ⟶ S₁} {x₂ : Spec (CommRingCat.of R) ⟶ S₂} {x₃ : Spec (CommRingCat.of R) ⟶ S₃}
variable {f : S₁ ⟶ S₂} {φ : G₁.left ⟶ G₂.left}

theorem ModelDimension.Tan.exists_corr (h : IsGrpPullback G₁ G₂ f φ) (hact : ∀ a, (a₁ a).left ≫ φ = φ ≫ (a₂ a).left)
    (hx : x₁ ≫ f = x₂) : ∃ C : Corr G₁ G₂ a₁ a₂ x₁ x₂, ∀ v, (C.e v).left = v.left ≫ φ := by sorry
