-- Prove2me | Theorems.hex_3c.hex_e7.Thm_MultidimBFM_claim_4_1
-- name    : MultidimBFM.claim_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:10:53.746829+00:00
-- url     : https://prove2.me/theorems/3ce7100a-e161-5b3c-b176-d3b0c84bfe75
-- title:
--   Claim 4.1 — XOS: the marginal losses over a partition sum to at most v(S)
-- statement:
--   Let $v:2^U\to\mathbb R_+$ be an XOS valuation. For every $S\subseteq U$ and every partition $A_1,\dots,A_r$ of $U$,
--   $$\sum_{i\in[r]}\big(v(S)-v(S-A_i)\big)\le v(S).$$
--
--   Differences from the source:
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: partition A_1, …, A_r of U → a labelling part : Fin n → Fin r with A_i = {e | part e = i}; reason: empty labels contribute v(S) − v(S) = 0, so the sum equals the sum over the nonempty parts of every partition
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Claim 4.1, p. 16, PDF 17

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting

namespace MultidimBFM

open Finset

/-- **Claim 4.1** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design,
arXiv:2508.09367v3, Claim 4.1, p. 16, PDF 17). Let `v : 2^U → ℝ₊` be an XOS valuation. Then for
any `S ⊆ U` and any partition `A_1, …, A_r` of `U`, `Σ_{i ∈ [r]} (v(S) − v(S − A_i)) ≤ v(S)`.

**Formalization Note.** The partition is a labelling `part : Fin n → Fin r` with
`A_i = {e | part e = i}`; empty labels contribute `v(S) − v(S) = 0`, so this is exactly the
paper's sum over the (nonempty) parts. XOS is `CompDesignBFM.IsXOS` plus `v ≥ 0`. -/
theorem claim_4_1 {n r : ℕ} (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (S : Finset (Fin n)) (part : Fin n → Fin r) :
    ∑ i : Fin r, (v S - v (S \ univ.filter (fun e => part e = i))) ≤ v S := by sorry

end MultidimBFM
