-- Prove2me | Theorems.hex_3f.hex_e3.Thm_SellSuppInfo_three_type_obstruction
-- name    : SellSuppInfo.three_type_obstruction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:40.991544+00:00
-- url     : https://prove2.me/theorems/3fe3e889-c640-5044-af52-2d159f7d4829
-- title:
--   A three-type obstruction to full surplus extraction
-- statement:
--   Assume every action is optimal in some state and matching utility fails. There are three private signals such that every supplement $\sigma$ fully informing the first type satisfies $$\max\{V(\sigma\mid\pi_2),V(\sigma\mid\pi_3)\}>\bar U-U(\pi_1).$$ Thus an efficient signal priced at the first type’s willingness to pay necessarily attracts a different buyer.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, proof of Theorem 1 (converse), pp. 37–39, Figure 10 and the two cases in Step 2.

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening
open SellSuppInfo

theorem SellSuppInfo.three_type_obstruction {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (hs : Function.Surjective D.aStar) (hn : ¬ MatchingUtility D) :
    ∃ π₁ π₂ π₃ : Signal Ω, ∀ σ : Signal Ω, Ujoin D σ π₁ = Ubar D →
      Ubar D - U D π₁ < V D σ π₂ ∨ Ubar D - U D π₁ < V D σ π₃ := by sorry
