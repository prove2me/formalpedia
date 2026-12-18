-- Prove2me | Theorems.hex_10.hex_c3.Thm_ChaosAutobid_lemma_4_2
-- name    : ChaosAutobid.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:16.757414+00:00
-- url     : https://prove2.me/theorems/10c3d722-c1d9-5805-afb9-d3a3d38f0a7d
-- title:
--   Lemma 4.2 — period 3: for η ≥ max{1, ln(3v−1)/(v−1)} the map of (7) under (9) has a period-3 point in (1, v)
-- statement:
--   **Lemma 4.2** (period 3). Let $v > 1$ and let $F$ be the map associated with (7) under the valuation profile (9) (either coordinate of the update (7) at $(m, m)$). For every $\eta \ge \max\{1, \ln(3v-1)/(v-1)\}$ there is $m \in (1, v)$ with $F^{(3)}(m) = m$, $F(m) \ne m$ and $F^{(2)}(m) \ne F(m)$.
--
--   Differences from the source:
--   - encoding: F the map associated with (7) under (9) → `map9 v η`: the first coordinate of the update (7) at the profile (m, m), computed from allocation (1); reason: the paper's one-dimensional map of the symmetric system (p. 16)
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 4.2, p. 17 (PDF 19); proof pp. 39–40 (PDF 41–42)

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid

/-- **Lemma 4.2** (period 3) (arXiv:2602.09118v1, p. 17, PDF 19; proof pp. 39–40, PDF 41–42): let
`F` be the map associated with (7) under the valuation profile (9), `v > 1`. For every learning rate
`η ≥ max{1, ln(3v − 1)/(v − 1)}` there is `m ∈ (1, v)` with `F^{(3)}(m) = m`, `F(m) ≠ m` and
`F^{(2)}(m) ≠ F(m)`. -/
theorem lemma_4_2 (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, (map9 v hv η)^[3] m = m ∧ map9 v hv η m ≠ m ∧
      (map9 v hv η)^[2] m ≠ map9 v hv η m := by sorry

end ChaosAutobid
