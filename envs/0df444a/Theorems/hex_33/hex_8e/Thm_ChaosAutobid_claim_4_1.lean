-- Prove2me | Theorems.hex_33.hex_8e.Thm_ChaosAutobid_claim_4_1
-- name    : ChaosAutobid.claim_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:19.510132+00:00
-- url     : https://prove2.me/theorems/338e60c4-9f83-5e86-be14-670d5e230d70
-- title:
--   Claim 4.1 — the entropic update (7) is the unique maximizer of the entropic mirror-descent objective
-- statement:
--   **Claim 4.1** (entropic mirror descent). For every autobidding system, learning rate $\eta > 0$, multiplier profile $m^{(t)}$ with positive entries and autobidder $i$, the set of maximizers over $m_i \ge 0$ of
--   $$\eta m_i u_i(m^{(t)}) - m_i\log m_i + m_i\log m_i^{(t)} + m_i - m_i^{(t)}$$
--   is exactly $\{m_i^{(t+1)}\}$, where $m^{(t+1)}$ is the update (7).
--
--   Differences from the source:
--   - generalization: m_i^{(t+1)} ∈ arg max_{m_i ≥ 0} {…} → the arg max equals {m_i^{(t+1)}}; reason: the objective is strictly concave, so the maximizer is unique; the singleton contains the printed membership and gives the 'equivalently expressed' reading
--   - encoding: m_i log m_i at m_i = 0; log m_i^{(t)} → Lean's Real.log 0 = 0, so 0 · log 0 = 0; m_i^{(t)} > 0; reason: 0 log 0 = 0 is the usual convention; multipliers are positive (p. 7) and log m_i^{(t)} needs it
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Claim 4.1, p. 15 (PDF 17)

import Mathlib
import Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics

namespace ChaosAutobid

/-- **Claim 4.1** (entropic mirror descent) (arXiv:2602.09118v1, p. 15, PDF 17): for every system,
learning rate `η > 0` and multiplier profile `m^{(t)}` with positive entries, the update (7) of every
autobidder `i` is the maximizer over `m_i ≥ 0` of
`η m_i u_i(m^{(t)}) − m_i log m_i + m_i log m_i^{(t)} + m_i − m_i^{(t)}`; the maximizer is unique,
so the set of maximizers is exactly `{m_i^{(t+1)}}`.

**Formalization Note** `0 log 0 = 0` through Lean's `Real.log 0 = 0`. The page states membership in
the arg max; the statement gives the arg max as the singleton, which contains the printed claim and
the "equivalently expressed" reading. -/
theorem claim_4_1 {n : ℕ} (S : System n) (η : ℝ) (hη : 0 < η) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (i : Fin n) :
    {y : ℝ | 0 ≤ y ∧ ∀ z : ℝ, 0 ≤ z →
        η * z * S.utility m i - z * Real.log z + z * Real.log (m i) + z - m i ≤
          η * y * S.utility m i - y * Real.log y + y * Real.log (m i) + y - m i} =
      {S.entropicStep η m i} := by sorry

end ChaosAutobid
