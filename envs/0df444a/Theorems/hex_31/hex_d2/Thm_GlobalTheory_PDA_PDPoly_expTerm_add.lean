-- Prove2me | Theorems.hex_31.hex_d2.Thm_GlobalTheory_PDA_PDPoly_expTerm_add
-- name    : GlobalTheory.PDA.PDPoly.expTerm_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:07:39.26936+00:00
-- url     : https://prove2.me/theorems/31d2f0fc-7ae3-47ba-94d3-cccb2e721fdd
-- title:
--   PDPoly: exp Term add
-- statement:
--   The PDPoly construction uses the exp Term add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L146-L151

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.PDPoly.expTerm_add (Q : PDPoly B) (k : ℕ) (a b : B) :
    Q.expTerm k (a + b) = Q.expTerm k a * Q.expTerm k b := by sorry
