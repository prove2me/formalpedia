-- Prove2me | Theorems.hex_3e.hex_be.Thm_PositivityTheory_Xgf_BaseChangeTangents_push_scale
-- name    : PositivityTheory.Xgf.BaseChangeTangents.push_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:07:43.28045+00:00
-- url     : https://prove2.me/theorems/3ebeae05-a2d6-5c4d-b650-3103abe2cd6a
-- title:
--   Base Change Tangents: push scale
-- statement:
--   The Base Change Tangents construction uses the push scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean#L233-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean#L233-L237

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.BaseChangeTangents
variable {S : Scheme.{0}} {K : Type} [CommRing K] {G : Over S} [GrpObj G] {G' : Over (Sp K)} [GrpObj G']
  {y₀ : Sp K ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G y₀ φ)
include hp

theorem PositivityTheory.Xgf.BaseChangeTangents.push_scale (c : K) (s : epsAt (𝟙 (Sp K)) ⟶ G') :
    push hp (LieTangent.epsScale _ c ≫ s) = LieTangent.epsScale _ c ≫ push hp s := by sorry
