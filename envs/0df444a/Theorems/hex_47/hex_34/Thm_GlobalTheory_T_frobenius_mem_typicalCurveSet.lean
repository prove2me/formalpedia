-- Prove2me | Theorems.hex_47.hex_34.Thm_GlobalTheory_T_frobenius_mem_typicalCurveSet
-- name    : GlobalTheory.T.frobenius_mem_typicalCurveSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T05:59:18.903491+00:00
-- url     : https://prove2.me/theorems/4734dfa8-b165-477f-9a15-e9818fce529a
-- title:
--   T: frobenius mem typical Curve Set
-- statement:
--   The T construction uses the frobenius mem typical Curve Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/FrobeniusMemTypicalCurveSetStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/FrobeniusMemTypicalCurveSetStatement.lean#L12-L13

import Mathlib
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_1c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSetStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_mem_typicalCurveSet : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → ∀ g, ∀ x ∈ X.TySet V g, Fs V.l x ∈ X.TySet V g := by sorry
