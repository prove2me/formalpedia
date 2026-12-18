-- Prove2me | Theorems.hex_22.hex_e1.Thm_CarbonPricingTraffic_section_3_1_wardrop_set_compact
-- name    : CarbonPricingTraffic.section_3_1_wardrop_set_compact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:30:15.278086+00:00
-- url     : https://prove2.me/theorems/22e12563-021c-5bff-808f-c690cba117b8
-- title:
--   $F$ is nonempty, compact and convex; the Wardrop set of a continuous cost is nonempty and compact
-- statement:
--   Let
--   $$
--   F=\Big\{x\in\mathbb R^P:\ x\ge0,\ \textstyle\sum_{p\in P_i}x_{i,p}=d_i\ \text{for all commodities } i\Big\}
--   $$
--   be the set of feasible flows. Then:
--   1. $F$ is nonempty, compact and convex;
--   2. for every cost function $c:F\to\mathbb R^P$ that is continuous on $F$, the set of Wardrop equilibria of $c$ is nonempty and compact.
--
--   These are the topological facts behind Browder's existence theorem for the variational inequality (Section 3.1) and behind the Kakutani argument of Theorem 3.4, whose domain "is nonempty, compact, and convex". Compactness of the equilibrium set is what makes limits of equilibria equilibria again, as used in the proof of Claim 5.1. Item 2 applies in particular to the priced costs $c^\lambda=\tau+\sum_j\lambda_jg_j$ whenever $\tau$ and $g$ are continuous.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.1 (p. 10, Browder's theorem) and proof of Theorem 3.4 (p. 15)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **The feasible set and the Wardrop set are compact** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.1, p. 10: Browder's theorem "for
continuous maps defined on a compact convex subset of `ℝ^n`", and the proof of Theorem 3.4, p. 15:
"Its domain is nonempty, compact, and convex"). The set `F` of feasible flows is nonempty, compact
and convex. For every cost function `c` continuous on `F`, the set of Wardrop equilibria of `c` is
nonempty and compact. -/
theorem section_3_1_wardrop_set_compact (N : Inst) (c : N.Flow → N.Flow)
    (hc : ContinuousOn c N.feasible) :
    N.feasible.Nonempty ∧ IsCompact N.feasible ∧ Convex ℝ N.feasible ∧
      {x | N.IsWardrop c x}.Nonempty ∧ IsCompact {x | N.IsWardrop c x} := by sorry

end CarbonPricingTraffic
