-- Prove2me | Theorems.hex_04.hex_bc.Thm_UnionClosedWojcik_pow2_supporting_line
-- name    : UnionClosedWojcik.pow2_supporting_line
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:07:12.541394+00:00
-- url     : https://prove2.me/theorems/04bc4647-aeef-5ca8-b937-fb2cebabb6bd
-- title:
--   Exact Discrete Supporting Line for $d \mapsto 2^d$ Through $q$ and $q+1$
-- statement:
--   For all $q, d \in \mathbb{N}$, the exponential function $2^d$ lies on or above its secant chord through $(q, 2^q)$ and $(q + 1, 2^{q+1})$:
--
--   $$2^q \cdot (d + 1) \;\le\; 2^d + q \cdot 2^q.$$
--
--   Equivalently, $2^d \ge 2^q (1 + d - q)$, avoiding all logarithms and floating-point arithmetic.
--
--   **Formalization Note** Constructive case analysis on $d \le q$ vs $d > q$ (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L179-L203

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.pow2_supporting_line (q d : Nat) :
    2 ^ q + d * 2 ^ q ≤ 2 ^ d + q * 2 ^ q := by sorry
