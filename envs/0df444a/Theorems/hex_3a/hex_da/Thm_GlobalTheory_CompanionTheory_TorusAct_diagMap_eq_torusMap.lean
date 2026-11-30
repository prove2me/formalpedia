-- Prove2me | Theorems.hex_3a.hex_da.Thm_GlobalTheory_CompanionTheory_TorusAct_diagMap_eq_torusMap
-- name    : GlobalTheory.CompanionTheory.TorusAct.diagMap_eq_torusMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:11.273523+00:00
-- url     : https://prove2.me/theorems/3ada24b5-4ae6-4400-9894-bb194c07d92a
-- title:
--   Torus Act: diag Map eq torus Map
-- statement:
--   The Torus Act construction uses the diag Map eq torus Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusExtensionModuleStructure.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusExtensionModuleStructure.lean#L22-L24

import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ac.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAct

theorem GlobalTheory.CompanionTheory.TorusAct.diagMap_eq_torusMap {S : Scheme.{0}} {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (u : Y →+ X) :
    GlobalTheory.Diag.diagMap S u = GlobalTheory.SplitTorus.torusMap S u := by sorry
