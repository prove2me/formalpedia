-- Prove2me | solution 1 for PriceCapacities.UpperBound.AssumingTerminalEmbedding.theorem_9_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:38:13.111833+00:00
-- url     : https://prove2.me/submissions/e753abd8-3d5a-4bd2-b12a-22be9cf5b212

import Theorems.hex_ec.hex_ee.Thm_PriceCapacities_UpperBound_theorem_9_1
import Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
open CapCoreset

theorem solution (hTE : TerminalEmbeddingLemma) (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ z * min (k : ℝ) (ε⁻¹ ^ 2)) * plog (k / ε) ^ C :=
  PriceCapacities.UpperBound.theorem_9_1 hTE PriceCapacities.UpperBound.proposition_5_7 z hz
