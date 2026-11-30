-- Prove2me | Theorems.hex_48.hex_5b.Thm_ModelDimension_Tan_mem_eigSp
-- name    : ModelDimension.Tan.mem_eigSp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:58.451221+00:00
-- url     : https://prove2.me/theorems/485b0086-fd30-513a-8f7a-46d2019e66f3
-- title:
--   Tan: mem eig Sp
-- statement:
--   The Tan construction uses the mem eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L113-L115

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
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]

theorem ModelDimension.Tan.mem_eigSp {Li : Type} [AddCommGroup Li] [Module F Li] {O : Type} [CommRing O]
    (ρ : O →+* Module.End F Li) (σ : O →+* F) (w : Li) : w ∈ eigSp ρ σ ↔ ∀ a, ρ a w = σ a • w := by sorry
