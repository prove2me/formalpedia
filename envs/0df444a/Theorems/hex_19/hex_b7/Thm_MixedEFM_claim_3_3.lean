-- Prove2me | Theorems.hex_19.hex_b7.Thm_MixedEFM_claim_3_3
-- name    : MixedEFM.claim_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:12.052857+00:00
-- url     : https://prove2.me/theorems/19b73967-a828-5e43-b323-65a9f1e877f5
-- title:
--   Claim 3.3 — turn an EFM money allocation into an EFM cake allocation
-- statement:
--   Under $u_i(C)\in\{0,1\}$, let $A$ be an EF1 allocation of the items. If the agents valuing the cake at one have non-negative payments summing to one and their fixed bundles with those payments are EFM with money among themselves, there is a measurable partition of the cake, empty for every zero-cake-value agent, that keeps $A$ and makes the mixed allocation EFM.
--
--   Differences from the source:
--   - generalization: A is the EF1 and envy-freeable allocation fixed in the proof of Theorem 3.2 → A is any EF1 allocation (envy-freeability not assumed); reason: the proof of the claim on pp. 10-11 uses only EF1 of A; the source instance satisfies the Lean hypotheses.
--   - encoding: a non-negative density f_i on [0,1] with u_i(X) = ∫_X f_i a real number → density measurable, IntegrableOn [0,1] and non-negative on [0,1]; reason: the paper's cake utilities are finite reals, and Lean's integral would silently be 0 for a non-integrable density.
-- source:
--   arXiv:2511.04891v2, Claim 3.3, p. 10

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

noncomputable section

namespace MixedEFM

open MeasureTheory

/-- Claim 3.3 (arXiv:2511.04891v2, p.10), with its governing normalization and EF1
hypothesis made explicit. -/
theorem claim_3_3 {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
    [Fintype Item] [DecidableEq Item] (I : Model Agent Item) (C : Cake Agent)
    (A : Allocation Agent Item) (p : Agent → ℝ)
    (hC : C.Valid) (hnorm : C.Normalized) (hEF1 : Fairness.EF1 I A)
    (hpay : Fairness.EFMWithMoneyOn I A p
      (Finset.univ.filter fun i => C.utility i (Set.Icc (0 : ℝ) 1) = 1))
    (hsum : ∑ i ∈ (Finset.univ.filter fun i => C.utility i (Set.Icc (0 : ℝ) 1) = 1), p i = 1) :
    ∃ X : MixedAllocation Agent Item, X.items = A ∧
      (∀ i, C.utility i (Set.Icc (0 : ℝ) 1) = 0 → X.piece i = ∅) ∧
      Fairness.EFM I C X := by sorry

end MixedEFM
