-- Prove2me | Theorems.hex_41.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_pull_isFrameAt
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPull.pull_isFrameAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:42.972729+00:00
-- url     : https://prove2.me/theorems/4190ac08-440b-523d-8519-8fbdfed5547b
-- title:
--   Flag Pull: pull is Frame At
-- statement:
--   The Flag Pull construction uses the pull is Frame At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L48-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L48-L71

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X X' : Scheme.{0}} {Ω Ω' E F : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F]
  [Module Ω' F] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
  {j : E →+ F}

theorem GlobalTheory.CompanionTheory.Ar.FlagPull.pull_isFrameAt (hd : Dominates ξ' ξ f i) (hj : IsExtOver i j) {L : Lat ξ E} {r : ℕ} {b : Fin r → E}
    (p' : Cpt ξ') (hp : genPt ξ ⤳ f p'.1) (hb : L.IsFrameAt b ⟨f p'.1, hp⟩) :
    (L.pull ξ' f j).IsFrameAt (fun k => j (b k)) p' := by sorry
