-- Prove2me | Theorems.hex_26.hex_d2.Thm_GlobalTheory_UU_KModel_inK_pull_of_ker
-- name    : GlobalTheory.UU.KModel.inK_pull_of_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:34.27615+00:00
-- url     : https://prove2.me/theorems/26d201d3-9191-58ce-b642-86291f06ff4b
-- title:
--   KModel: in K pull of ker
-- statement:
--   The KModel construction uses the in K pull of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/InKLbPowIffPowEqOne.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/InKLbPowIffPowEqOne.lean#L113-L116

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T : Over S}

theorem GlobalTheory.UU.KModel.inK_pull_of_ker {B' : Over S} [GrpObj B'] (F : B' ⟶ B) [IsMonHom F] (hL : L.IsLB) (x : T ⟶ B')
    (hx : x ≫ F = 1) : InK B' (L.pull F.left) x := by sorry
