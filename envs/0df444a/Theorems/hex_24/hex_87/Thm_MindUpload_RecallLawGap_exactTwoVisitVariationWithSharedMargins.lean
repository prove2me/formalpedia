-- Prove2me | Theorems.hex_24.hex_87.Thm_MindUpload_RecallLawGap_exactTwoVisitVariationWithSharedMargins
-- name    : MindUpload.RecallLawGap.exactTwoVisitVariationWithSharedMargins
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T08:38:12.902476+00:00
-- url     : https://prove2.me/theorems/2487e9eb-637d-5008-a4aa-6c82c9739428
-- title:
--   Exact joint recall divergence with identical single-visit success probabilities
-- statement:
--   In a fictional two-visit recall exercise, two protocols have the same early recall probability $p$ and the same late recall probability $q$. Within each protocol, early and late successes may be dependent; the protocols need not have the same joint law. For two distributions $P_1,P_2$ over the four early/late outcomes, define their total variation distance as $\tfrac12\sum_o |P_1(o)-P_2(o)|$.
--
--   Prove that the exact set of distances attainable by two such joint laws is the real interval
--   $$\left[0,\ 2\bigl(\min(p,q)-\max(0,p+q-1)\bigr)\right].$$
--   In the formalization, $r$ and $s$ are the two probabilities of success on both visits. Each law has cells $(r,p-r,q-r,1-p-q+r)$ or the analogous four cells for $s$. Nonnegativity is enforced and the cells already sum to one. When $p=q=1/2$, the upper endpoint is $1$, so the protocols may even have disjoint sets of possible paired outcomes despite matching the single-visit probabilities.
--
--   The public ENGRAM example motivates the distinction between a delay-specific result and a claim about joint behavior. This synthetic variant assumes paired outcomes and exact probabilities. It makes no inference about real retention, treatment effects, or unpaired groups.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.RecallLawGap

theorem exactTwoVisitVariationWithSharedMargins
    (p q h : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∃ r s : ℝ,
      0 ≤ r ∧ r ≤ p ∧ r ≤ q ∧ 0 ≤ 1-p-q+r ∧
      0 ≤ s ∧ s ≤ p ∧ s ≤ q ∧ 0 ≤ 1-p-q+s ∧
      h = (|r-s| + |(p-r)-(p-s)| + |(q-r)-(q-s)| +
        |(1-p-q+r)-(1-p-q+s)|)/2) ↔
      0 ≤ h ∧ h ≤ 2*(min p q - max 0 (p+q-1)) := by sorry

end MindUpload.RecallLawGap
