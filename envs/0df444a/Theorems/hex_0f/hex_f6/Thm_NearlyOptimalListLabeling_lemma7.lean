-- Prove2me | Theorems.hex_0f.hex_f6.Thm_NearlyOptimalListLabeling_lemma7
-- name    : NearlyOptimalListLabeling.lemma7
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:59:17.238048+00:00
-- url     : https://prove2.me/theorems/0ff69bce-e58e-5c4f-b175-17e3cd98eb95
-- title:
--   Lemma 7 — rebuild, reset, and tiny-leaf cost
-- statement:
--   The expected total work from rebuilds, resets, and tiny leaves on each prefix of length $\ell$ is
--   $$
--   O\!\left(\ell(\log n)(\log\log n)^3\right).
--   $$
--
--   This accounting uses the size of the affected segment for a rebuild or reset. The tiny leaf bound uses the size of its own local array.
--
--   **Formalization note.** The bound is on every legal fixed insertion prefix, after free preloading. It assumes a valid leaf procedure with its uniform $O(\log^2 m_\pi)$ cost bound and applies for sufficiently large arrays at the chosen $b>0$ and $a\ge100b$. The execution charges a reset or rebuild the full segment size.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.1, pp. 9–10. https://arxiv.org/pdf/2405.00807v1#page=10

import Definitions.hex_c2.hex_01.Def_NearlyOptimalListLabeling_Execution

namespace NearlyOptimalListLabeling

theorem lemma7 (a b : ℝ) (hb : 0 < b) (hab : 100 * b ≤ a)
    (leaf : LeafRule) (hvalid : leaf.valid) (hcost : leaf.efficient) :
    ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (initial inserts : List ℕ),
      Execution.AdmissibleInput m initial inserts →
      Execution.averageWork ⟨m / 2, a, b⟩ leaf m initial inserts ChargeBreakdown.ordinary ≤
        ENNReal.ofReal (C * inserts.length * seeSawRate (m / 2)) := by sorry

end NearlyOptimalListLabeling
