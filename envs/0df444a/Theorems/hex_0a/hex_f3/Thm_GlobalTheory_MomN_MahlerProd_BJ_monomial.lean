-- Prove2me | Theorems.hex_0a.hex_f3.Thm_GlobalTheory_MomN_MahlerProd_BJ_monomial
-- name    : GlobalTheory.MomN.MahlerProd.BJ_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:45:59.488503+00:00
-- url     : https://prove2.me/theorems/0af3abaa-3a46-5847-b003-5b1b1c85a4b1
-- title:
--   Mahler Prod: BJ monomial
-- statement:
--   The Mahler Prod construction uses the BJ monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L147-L150

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {κ : Type} [Fintype κ]
open MvPolynomial

theorem GlobalTheory.MomN.MahlerProd.BJ_monomial (v : κ → V) (F G : V → ℂ) (e : κ ⊕ κ →₀ ℕ) (c : ℂ) :
    BJ v F G (monomial e c) = c * (monoJet v F (Finsupp.sumFinsuppAddEquivProdFinsupp e).1 *
      monoJet v G (Finsupp.sumFinsuppAddEquivProdFinsupp e).2) := by sorry
