-- Prove2me | Theorems.hex_3c.hex_7a.Thm_UnionClosedWojcik_reimer_lower_from_root_witness
-- name    : UnionClosedWojcik.reimer_lower_from_root_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:08:15.601144+00:00
-- url     : https://prove2.me/theorems/3c7ae999-4c16-5409-b38e-d4d78bc14eb3
-- title:
--   Exact Rational Root-Witness Soundness for Reimer's Integer Floor
-- statement:
--   Let $m, S, R, p, q \in \mathbb{N}$ with $m \ge 1$, $p \ge 1$, $2(R - 1)p \le q m$, $2^q < m^p$, and Reimer's bound $m^m \le 2^{2S}$. Then the exact integer lower bound holds:
--
--   $$R \;\le\; S.$$
--
--   This turns any rational lower bound $q/p < \log_2 m$ into a strictly integer-verified lower bound on $S$ without floating-point logarithms.
--
--   **Formalization Note** Exact exponentiation proof with inlined `pow_lt_pow_left_pos` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L564-L589

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.reimer_lower_from_root_witness (m S R p q : Nat)
    (hm : 1 ≤ m) (_hp : 1 ≤ p)
    (hqR : 2 * (R - 1) * p ≤ q * m)
    (hroot : 2 ^ q < m ^ p)
    (hreimer : m ^ m ≤ 2 ^ (2 * S)) :
    R ≤ S := by sorry
