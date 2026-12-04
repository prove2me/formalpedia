-- Prove2me | Theorems.hex_2b.hex_50.Thm_GlobalTheory_Core_Rk_TopParam_card_Dset_le
-- name    : GlobalTheory.Core.Rk.TopParam.card_Dset_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:10.721621+00:00
-- url     : https://prove2.me/theorems/2b50e8e7-f5f5-5891-9079-7b0e406e1a13
-- title:
--   Top Param: card Dset le
-- statement:
--   The Top Param construction uses the card Dset le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NegHarishChandraParamRevEqWeylWeightTop.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NegHarishChandraParamRevEqWeylWeightTop.lean#L34-L50

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_cb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NegHarishChandraParamRevEqWeylWeightTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TopParam

theorem GlobalTheory.Core.Rk.TopParam.card_Dset_le (R : Ranks) (h : HCParam R) : (Dset R h).card ≤ R.N R.m - 1 := by sorry
