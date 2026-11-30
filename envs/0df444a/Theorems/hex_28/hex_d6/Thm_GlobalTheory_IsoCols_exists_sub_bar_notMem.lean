-- Prove2me | Theorems.hex_28.hex_d6.Thm_GlobalTheory_IsoCols_exists_sub_bar_notMem
-- name    : GlobalTheory.IsoCols.exists_sub_bar_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:58.610942+00:00
-- url     : https://prove2.me/theorems/28d67286-d8aa-4daa-a08e-7df2fe5426aa
-- title:
--   Iso Cols: exists sub bar not Mem
-- statement:
--   The Iso Cols construction uses the exists sub bar not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L161-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L161-L178

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CharDepth GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.IsoCols
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.IsoCols.exists_sub_bar_notMem (H : Host E) {w : Ideal (𝓞 E)} (hw : w ≠ ⊤) : ∃ y, y - H.bar y ∉ w := by sorry
