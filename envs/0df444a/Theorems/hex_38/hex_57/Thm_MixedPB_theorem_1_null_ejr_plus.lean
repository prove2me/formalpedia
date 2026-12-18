-- Prove2me | Theorems.hex_38.hex_57.Thm_MixedPB_theorem_1_null_ejr_plus
-- name    : MixedPB.theorem_1_null_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:28.066699+00:00
-- url     : https://prove2.me/theorems/38570764-0e42-5437-aa31-728020a8bb10
-- title:
--   Theorem 1 — MES Null guarantees alpha-budget EJR+
-- statement:
--   Every mixed execution containing MES with Null pre-allocation, at any position and under every MES tie-breaking, has a final output satisfying $\alpha$-budget EJR+ up to any project.
--
--   Differences from the source:
--   - reading: EJR+ quantifies over every voter group → nonempty voter groups; reason: the literal empty-group reading makes the axiom fail vacuously for almost every outcome.
--   - encoding: MES and mixed rules as algorithms → run and stage relations; reason: retains every tie-breaking, position, and later constituent rule.
-- source:
--   arXiv:2606.23320v2, Theorem 1, PDF p. 10

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB

/-- Theorem 1, PDF p. 10.  The MES outcome is the actual intermediate output,
but the conclusion concerns the mixed rule's final output; every terminal MES run is included. -/
theorem theorem_1_null_ejr_plus
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hnull : IsNullPayment π)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I α final := by sorry

end MixedPB
