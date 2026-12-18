-- Prove2me | Theorems.hex_1a.hex_f8.Thm_MixedPB_proposition_9_intermediate_ex_post_fail
-- name    : MixedPB.proposition_9_intermediate_ex_post_fail
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:19.129609+00:00
-- url     : https://prove2.me/theorems/1af849fe-3822-5ae0-bd48-4503b94cec4c
-- title:
--   Proposition 9 — intermediate and ex-post increases lose the Value-Based guarantee
-- statement:
--   In the exact 100-voter instance with $B=B_{MES}=c(P_0)=10000$, $\beta=1000$, and $x=1$, both intermediate and ex-post Value-Based profiles have minimum share $1.1$ and admit the displayed EJR+ violation.
--
--   Differences from the source:
--   - reading: the source writes $B_{MES}$ only implicitly → $B_{MES}=c(P_0)=10000$ and $\alpha=0$; reason: this is forced by $\alpha_{Value-Based}(0)=1$ and the displayed data.
--   - encoding: decimal shares $1.1$ and $0.605$ → exact rationals $11/10$ and $121/200$; reason: identical values.
-- source:
--   arXiv:2606.23320v2, Proposition 9, PDF p. 32

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

inductive Prop9Project
  | p0
  | p1
  | singleton : Fin 100 → Prop9Project
  deriving DecidableEq, Fintype

def prop9Cost : Prop9Project → ℝ
  | .p0 => 5000
  | .p1 => 5100
  | .singleton _ => 50

def prop9Approvals (i : Fin 100) : Finset Prop9Project :=
  Finset.univ.filter fun p => match p with
    | .p0 | .p1 => True
    | .singleton j => i = j

def prop9Preselected : Finset Prop9Project :=
  Finset.univ.filter fun p => match p with | .p0 | .singleton _ => True | .p1 => False

/-- Proposition 9, PDF p. 32.  The reading `B_MES = c(P₀) = 10000`, hence
`α = 0`, is explicit.  Both intermediate and ex-post variants have minimum
share `1.1` and the same EJR+ violation. -/
theorem proposition_9_intermediate_ex_post_fail :
    ∃ (I : Instance 100 Prop9Project)
      (πI bI π0 b0 bP : Fin 100 → ℝ),
      I.budget = 10000 ∧ I.cost = prop9Cost ∧ I.approvals = prop9Approvals ∧
      costSet I prop9Preselected = 10000 ∧
      IsValueBasedPayment I I.cost 10000 prop9Preselected πI 0 ∧
      IsIntermediateIncrease I prop9Preselected 0 1000 1 πI bI ∧
      IsMinimumVoterBudgetShare I πI bI (11 / 10) ∧
      IsCostMESOutcome I prop9Preselected bI prop9Preselected ∧
      ¬ EJRPlus I (11 / 10) prop9Preselected ∧
      IsValueBasedPayment I I.cost 10000 prop9Preselected π0 0 ∧
      IsExPostIncrease I prop9Preselected 0 1000 1 π0 b0 bP ∧
      IsMinimumVoterBudgetShare I π0 bP (11 / 10) ∧
      IsCostMESOutcome I prop9Preselected bP prop9Preselected ∧
      ¬ EJRPlus I (11 / 10) prop9Preselected := by sorry

end MixedPB
