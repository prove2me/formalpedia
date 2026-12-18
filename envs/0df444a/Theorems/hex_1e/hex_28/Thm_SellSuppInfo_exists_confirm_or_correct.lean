-- Prove2me | Theorems.hex_1e.hex_28.Thm_SellSuppInfo_exists_confirm_or_correct
-- name    : SellSuppInfo.exists_confirm_or_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:58:36.565554+00:00
-- url     : https://prove2.me/theorems/1e28843c-aae2-5939-b8bb-f8d8614ccc5c
-- title:
--   Existence of a confirm-or-correct signal
-- statement:
--   Given a private signal $\pi$ and a choice of action on each message, there exists a confirm-or-correct signal $$\sigma\in C(\pi).$$ This supplies an available contract for every report in the menu of Theorem 1.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, pp. 16–17, construction of C(π), and Theorem 1, p. 18.

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
open SellSuppInfo

theorem SellSuppInfo.exists_confirm_or_correct {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A) (π : Signal Ω) : ∃ σ : Signal Ω, IsConfirmOrCorrect D a π σ := by sorry
