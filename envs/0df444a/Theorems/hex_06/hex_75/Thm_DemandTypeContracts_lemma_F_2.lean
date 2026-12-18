-- Prove2me | Theorems.hex_06.hex_75.Thm_DemandTypeContracts_lemma_F_2
-- name    : DemandTypeContracts.lemma_F_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:33.098044+00:00
-- url     : https://prove2.me/theorems/0675f0f9-3b99-5268-88f0-2d9ca4829950
-- title:
--   Lemma F.2 (corrected: n at least 2)
-- statement:
--   For every n at least two there is a sequence of at least (sqrt 2)^(sqrt n) bundles whose consecutive transitions are costly one- or two-substitutions in the printed sense.
--
--   Differences from the source:
--   - correction: every positive n → n≥2; reason: at n=1 the lower bound forces at least two sets but neither printed costly substitution can occur, while the proof's construction and the direct small-n chain apply from n=2 onward
-- source:
--   arXiv:2604.15125v1, Lemma F.2, p. 33

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma F.2, p. 33, corrected from n > 0 to n ≥ 2. -/
theorem lemma_F_2 :
    ∀ n : ℕ, 2 ≤ n → ∃ (k : ℕ) (S : ℕ → Bundle n),
      Real.rpow (Real.sqrt 2) (Real.sqrt n) ≤ k ∧
      ∀ i, i + 1 < k →
        (CostlyOneSubstitution (S i) (S (i + 1)) ∨
          CostlyTwoSubstitution (S i) (S (i + 1))) := by sorry

end DemandTypeContracts
