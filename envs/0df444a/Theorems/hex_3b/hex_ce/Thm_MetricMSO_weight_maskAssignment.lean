-- Prove2me | Theorems.hex_3b.hex_ce.Thm_MetricMSO_weight_maskAssignment
-- name    : MetricMSO.weight_maskAssignment
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:58:04.693216+00:00
-- url     : https://prove2.me/theorems/3bce40b2-1012-5326-b78a-5be46efe0cf3
-- title:
--   Binary membership coordinates preserve the signed CMSO assignment objective
-- statement:
--   A single signed sum over selected tagged vertex and edge membership coordinates equals the published additive objective of the decoded assignment. An edge coordinate uses an actual unordered edge, counted once.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_17.hex_e1.Def_MetricMSO_MembershipMask
open MetricMSO
variable {I : Instance} {rV rE : ℕ}

namespace MetricMSO

theorem weight_maskAssignment (w : Weights I rV rE) (P : Finset (MembershipItem I rV rE)) :
    weight w (maskAssignment P) = ∑ p ∈ P, itemWeight w p := by sorry

end MetricMSO
