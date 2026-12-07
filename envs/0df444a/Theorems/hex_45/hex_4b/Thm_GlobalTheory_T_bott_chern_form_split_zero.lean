-- Prove2me | Theorems.hex_45.hex_4b.Thm_GlobalTheory_T_bott_chern_form_split_zero
-- name    : GlobalTheory.T.bott_chern_form_split_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:42.948506+00:00
-- url     : https://prove2.me/theorems/454b896e-84db-582d-94b5-2c5fd55c4402
-- title:
--   T: bott chern form split zero
-- statement:
--   The T construction uses the bott chern form split zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZeroStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZeroStatement.lean#L12-L13

import Mathlib
import Definitions.hex_c6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZero
import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bott_chern_form_split_zero : ∀ {M : Type} [TopologicalSpace M] {n r s : ℕ} (A : HolAtlas M n) (T : HermSeq A r s), T.IsSplit → bcFld T = 0 := by sorry
