-- Prove2me | solution 1 for PriceCapacities.UpperBound.Paper.corollary_9_8
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:38:16.606317+00:00
-- url     : https://prove2.me/submissions/124f598a-dcc3-4388-ad51-2df27723be88

import Theorems.hex_7d.hex_12.Thm_PriceCapacities_UpperBound_corollary_9_8
import Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
open CapCoreset

theorem solution (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      (HasDoublingDim X q ∨ HasDistPseudoDim X q) → ∀ P : WSet X, IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ z) * plog (k * (q + 1) / ε) ^ C :=
  PriceCapacities.UpperBound.corollary_9_8 PriceCapacities.UpperBound.proposition_5_7 z hz
