-- Prove2me | Theorems.hex_3d.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_TorusModel_IsCocharLie_pt_eq
-- name    : GlobalTheory.CompanionTheory.Ar.TorusModel.IsCocharLie.pt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:44:11.766705+00:00
-- url     : https://prove2.me/theorems/3dc77f8a-cf99-568d-9085-6ce5d5a666e4
-- title:
--   Is Cochar Lie: pt eq
-- statement:
--   The Is Cochar Lie construction uses the pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsCocharLieLieModel.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsCocharLieLieModel.lean#L127-L129

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]

theorem GlobalTheory.CompanionTheory.Ar.TorusModel.IsCocharLie.pt_eq {R : Type} [CommRing R] {x : Sp R ⟶ S} {M M' : LieModel (splitTorus S X) x (X →+ R)}
    (h : IsCocharLie M) (h' : IsCocharLie M') : M.pt = M'.pt := by sorry
