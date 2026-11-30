-- Prove2me | Theorems.hex_06.hex_31.Thm_GlobalTheory_Dict_MarkMove_comp_inv
-- name    : GlobalTheory.Dict.MarkMove.comp_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:24:15.957928+00:00
-- url     : https://prove2.me/theorems/063113f0-495a-552d-9f8e-ffbe9098c119
-- title:
--   Mark Move: comp inv
-- statement:
--   The Mark Move construction uses the comp inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CmHostUnitAddConjEqOne.lean#L217-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CmHostUnitAddConjEqOne.lean#L217-L235

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}

theorem GlobalTheory.Dict.MarkMove.comp_inv (l : Geo.Tor.Level H) {L : Lt E r} {mk mk' : Dw.La →ₗ[𝓞 E] (Fin r → E)}
    (h : IsMark l L mk) {f f' : Dw.La →ₗ[𝓞 E] Dw.La}
    (h1 : ∀ a, f a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La))
    (h2 : ∀ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk a = mk' (f a) + l.M • u)
    (h1' : ∀ a, f' a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La))
    (h2' : ∀ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk' a = mk (f' a) + l.M • u) (a : Dw.La) :
    Dw.ModN l.M (f' (f a) - a) := by sorry
