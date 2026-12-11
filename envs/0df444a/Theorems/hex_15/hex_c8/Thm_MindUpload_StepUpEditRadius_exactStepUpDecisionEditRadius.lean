-- Prove2me | Theorems.hex_15.hex_c8.Thm_MindUpload_StepUpEditRadius_exactStepUpDecisionEditRadius
-- name    : MindUpload.StepUpEditRadius.exactStepUpDecisionEditRadius
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T17:31:44.56892+00:00
-- url     : https://prove2.me/theorems/15c8fc4b-39d8-51e9-b459-961524e61252
-- title:
--   Exact p-value replacement budget for changing a step-up decision
-- statement:
--   A research audit reviews a family of $N$ reported p-values using the Benjamini–Hochberg step-up rule at a fixed level $0<\alpha<1$. For each threshold $t_k=\alpha k/N$, let $C_k$ count the original p-values at or below $t_k$. The rule rejects as many hypotheses as the largest positive rank $k$ with at least $k$ values at or below $t_k$, and rejects none if no such rank exists. Fix a decision boundary $1\le r\le N$ and allow replacement of at most $B$ p-values by arbitrary values in $[0,1]$. There is no restriction on which records may be replaced.
--
--   Prove both exact feasibility criteria:
--   $$
--   \begin{aligned}
--   \text{Fewer than }r\text{ rejections is attainable}
--   &\iff C_k< k+B\quad\text{for every }r\le k\le N,\\
--   \text{At least }r\text{ rejections is attainable}
--   &\iff C_k+B\ge k\quad\text{for some }r\le k\le N.
--   \end{aligned}
--   $$
--   The point is to decide how many suspect entries could change a reported threshold decision, without assuming independence or access to the exact p-values beyond the threshold counts. This is not a false discovery rate guarantee. In Lean, the p-values are indexed after sorting the original list, so the passing set at rank $k$ is the prefix of size $C_k$. An edited profile consists of an edit set of size at most $B$ and nested passing sets that agree with the original outside that edit set. On the finite threshold grid this retains precisely the information needed for the decision.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Finset.Card

namespace MindUpload.StepUpEditRadius
open Finset

def EditProfile (N B : ℕ) (C : ℕ → ℕ)
    (E : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  E ⊆ range N ∧ E.card ≤ B ∧ Monotone P ∧
  ∀ k, range (C k) \ E ⊆ P k ∧ P k ⊆ range (C k) ∪ E ∧ P k ⊆ range N

theorem exactStepUpDecisionEditRadius (N B r : ℕ) (C : ℕ → ℕ)
    (hr : 0 < r) (_hrN : r ≤ N) (hC : Monotone C) (hCN : ∀ k, C k ≤ N) :
    ((∃ E P, EditProfile N B C E P ∧ ∀ k, r ≤ k → k ≤ N → (P k).card < k) ↔
      (∀ k, r ≤ k → k ≤ N → C k < k+B)) ∧
    ((∃ E P, EditProfile N B C E P ∧ ∃ k, r ≤ k ∧ k ≤ N ∧ k ≤ (P k).card) ↔
      (∃ k, r ≤ k ∧ k ≤ N ∧ k ≤ C k+B)) := by sorry

end MindUpload.StepUpEditRadius
