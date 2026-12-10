-- Prove2me | Theorems.hex_29.hex_88.Thm_GlobalTheory_CuspEmb_isOpen_isPreconnected_dom
-- name    : GlobalTheory.CuspEmb.isOpen_isPreconnected_dom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:28:54.571461+00:00
-- url     : https://prove2.me/theorems/29889a1d-db59-54f2-b2d5-d3543197f37f
-- title:
--   Cusp Emb: is Open is Preconnected dom
-- statement:
--   The Cusp Emb construction uses the is Open is Preconnected dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialCHolInvariantMemNonZeroDivisors.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialCHolInvariantMemNonZeroDivisors.lean#L13-L20

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_9a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCHolInvariantMemNonZeroDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn GlobalTheory.CuspEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspEmb

theorem GlobalTheory.CuspEmb.isOpen_isPreconnected_dom {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U]
    [MulAction U C] (M : TwoLevels E r U C) (c : C) : IsOpen M.dom ∧ IsPreconnected M.dom := by sorry
