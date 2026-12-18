-- Prove2me | Theorems.hex_36.hex_b7.Thm_SellSuppInfo_confirm_or_correct_efficient
-- name    : SellSuppInfo.confirm_or_correct_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:00:56.327612+00:00
-- url     : https://prove2.me/theorems/36b7d482-7906-5229-94b4-8ba7b716c973
-- title:
--   Confirm-or-correct signals fully inform the intended type
-- statement:
--   For every private signal $\pi$ and every confirm-or-correct signal $\sigma$ for its selected actions, $$U(\sigma\vee\pi)=\bar U.$$ This is the efficiency requirement of the full extraction menu.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, proof of Theorem 1, Step 1, p. 35.

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
open SellSuppInfo

theorem SellSuppInfo.confirm_or_correct_efficient {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A) (π σ : Signal Ω) (hc : IsConfirmOrCorrect D a π σ) : Ujoin D σ π = Ubar D := by sorry
