-- Prove2me | Theorems.hex_01.hex_91.Thm_OnlineListLabeling_fixedAmbientCharge
-- name    : OnlineListLabeling.fixedAmbientCharge
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T23:47:40.352693+00:00
-- url     : https://prove2.me/theorems/0191f060-cd53-5957-bbfb-3f8afa35e7d6
-- title:
--   Average cost of a Zeno deletion with a fixed reference count
-- statement:
--   Let $K=k+1\ge32$ items occupy $M$ slots, where $0<\eta<1$, $\eta K>2$, and $M\ge(1+\eta)K$. Compare the priority-coupled ambient layouts before and after deleting a uniformly random rank. Both layouts use the reference count $K$ in their Zeno candidate windows.
--
--   Suppose that, for every priority table and depth $i$, the $2^{-i}$-weighted sum of inverse margins in the $K$-item layout is at most $b$, where $b\ge0$. Then the mean deletion cost is at most
--   $$
--   1+B b(\log_2 K)^{3/2}
--   $$
--   for an absolute constant $B$. Cost consists of one for the edit and one for each surviving rank that changes slots.
-- source:
--   Correction to Bender et al., https://arxiv.org/pdf/2203.02763#page=15 (Theorem 14), using Lemma 6 on PDF page 11.

import Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno

namespace OnlineListLabeling

theorem fixedAmbientCharge :
    ∃ B : ℝ, 0 < B ∧
      ∀ (M k : ℕ) (η b : ℝ), 32 ≤ k + 1 → 0 < η → η < 1 → 2 < η * (k + 1 : ℕ) →
        (1 + η) * (k + 1 : ℕ) ≤ M → 0 ≤ b →
        (∀ (p : Priority) (i : ℕ),
          (((zenoTree M (k + 1) η p).levelNodes i).map
            fun s => (s.slack (k + 1) η)⁻¹).sum / (2 : ℝ) ^ i ≤ b) →
        mean (fixedAmbientEditCost M k η) ≤ 1 + B * b * logThreeHalves (k + 1) := by sorry

end OnlineListLabeling
