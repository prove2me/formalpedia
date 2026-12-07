-- Prove2me | Theorems.hex_3e.hex_79.Thm_UnionClosedWojcik_sBin_add_pow2
-- name    : UnionClosedWojcik.sBin_add_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:06:27.457389+00:00
-- url     : https://prove2.me/theorems/3e7949b1-23bc-5d04-bb24-258e60d781d6
-- title:
--   Dyadic Block Decomposition of Cumulative Binary Weight $S_{\mathrm{bin}}(2^t + k)$
-- statement:
--   For every $t, k \in \mathbb{N}$ with $k \le 2^t$, the cumulative binary popcount sum `sBin` decomposes cleanly across the dyadic block $2^t$:
--
--   $$S_{\mathrm{bin}}(2^t + k) \;=\; S_{\mathrm{bin}}(2^t) + k + S_{\mathrm{bin}}(k).$$
--
--   **Formalization Note** Tracked reduction importing `popcount_add_pow2` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L72-L80

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.sBin_add_pow2 (t k : Nat) (hk : k ≤ 2 ^ t) :
    sBin (2 ^ t + k) = sBin (2 ^ t) + k + sBin k := by sorry
