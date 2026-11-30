-- Prove2me | Theorems.hex_2a.hex_00.Thm_GlobalTheory_MomN_MahlerProd_BJ_rename
-- name    : GlobalTheory.MomN.MahlerProd.BJ_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:59:37.534081+00:00
-- url     : https://prove2.me/theorems/2a00ca30-a641-4d70-9e17-6b772350c9c3
-- title:
--   Mahler Prod: BJ rename
-- statement:
--   The Mahler Prod construction uses the BJ rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L267-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L267-L276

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
open MvPolynomial
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.MomN.MahlerProd.BJ_rename (v : κ → V) (F G : V → ℂ) (p q : MvPolynomial κ ℂ) :
    BJ v F G (rename Sum.inl p * rename Sum.inr q) = LJ v F p * LJ v G q := by sorry
