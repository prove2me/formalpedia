-- Prove2me | solution 1 for PriceCapacities.UpperBound.Paper.lemma_9_5
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:38:22.402913+00:00
-- url     : https://prove2.me/submissions/bbcbdb0f-3cc6-4990-a086-95fa1207ea67

import Theorems.hex_78.hex_63.Thm_PriceCapacities_UpperBound_lemma_9_5
import Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
open CapCoreset

theorem solution (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (d + 1) * ε⁻¹ ^ z) * plog (k * (d + 1) / ε) ^ C :=
  PriceCapacities.UpperBound.lemma_9_5 PriceCapacities.UpperBound.proposition_5_7 z hz
