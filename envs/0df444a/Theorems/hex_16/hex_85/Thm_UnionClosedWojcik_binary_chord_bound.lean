-- Prove2me | Theorems.hex_16.hex_85.Thm_UnionClosedWojcik_binary_chord_bound
-- name    : UnionClosedWojcik.binary_chord_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:07:37.967857+00:00
-- url     : https://prove2.me/theorems/16858fd6-bb64-5b1c-a2d9-20449fbb871f
-- title:
--   Inductive Dyadic Chord Inequality ($2 S_{\mathrm{bin}}(k + 1) \le t \cdot k$)
-- statement:
--   For every $t \ge 1$ and every $k \in \mathbb{N}$ with $k + 2 \le 2^t$:
--
--   $$2\,S_{\mathrm{bin}}(k + 1) \;\le\; t \cdot k.$$
--
--   This exact dyadic chord inequality guarantees that the top-isolated lower bound $L_{\mathrm{top}}(r, m)$ lies above the straight chord connecting consecutive powers of two.
--
--   **Formalization Note** Tracked reduction importing `sBin_add_pow2` and `sBin_pow2` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L265-L304

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.binary_chord_bound (t : Nat) (ht : 1 ≤ t) :
    ∀ k : Nat, k + 2 ≤ 2 ^ t → 2 * sBin (k + 1) ≤ t * k := by sorry
