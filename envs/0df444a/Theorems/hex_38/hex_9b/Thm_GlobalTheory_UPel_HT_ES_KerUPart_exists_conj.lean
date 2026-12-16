-- Prove2me | Theorems.hex_38.hex_9b.Thm_GlobalTheory_UPel_HT_ES_KerUPart_exists_conj
-- name    : GlobalTheory.UPel.HT.ES.KerUPart.exists_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:44:34.514498+00:00
-- url     : https://prove2.me/theorems/389b7029-67f6-54d6-8534-0735853a44c9
-- title:
--   Ker UPart: exists conj
-- statement:
--   The Ker UPart construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroOfIsUnit.lean#L34-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroOfIsUnit.lean#L34-L66

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
import Definitions.hex_eb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
import Definitions.hex_9d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactor
import Definitions.hex_d7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroOfIsUnit
import Theorems.hex_26.hex_89.Thm_GlobalTheory_ThetaCoord_exists_conj
import Theorems.hex_03.hex_1d.Thm_GlobalTheory_UU_Weight_exists_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerUPart

theorem GlobalTheory.UPel.HT.ES.KerUPart.exists_conj {p : ℕ} [Fact p.Prime] (D : Datum p) (r : ℤ) (w : Ideal (𝓞 D.F)) (hw : w ≠ ⊤)
    (hu : uIdeal D r ≤ w) :
    ∃ J : Ideal (𝓞 D.F), IsCoprime (uIdeal D r) J ∧ uIdeal D r * J ≤ Ideal.span {(p : 𝓞 D.F)} := by sorry
