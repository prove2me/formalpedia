-- Prove2me | Theorems.hex_3b.hex_f7.Thm_GlobalTheory_Harm_card_le_card_add_finrank_ker
-- name    : GlobalTheory.Harm.card_le_card_add_finrank_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:28:13.311345+00:00
-- url     : https://prove2.me/theorems/3bf78799-c6ce-4698-8e2d-8a4484fab211
-- title:
--   Harm: card le card add finrank ker
-- statement:
--   The Harm construction uses the card le card add finrank ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L100-L105

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]

theorem GlobalTheory.Harm.card_le_card_add_finrank_ker [Fintype ι] (ε : ι → κ → K) :
    Fintype.card κ ≤ Fintype.card ι + finrank K (LinearMap.ker (Matrix.of ε).mulVecLin) := by sorry
