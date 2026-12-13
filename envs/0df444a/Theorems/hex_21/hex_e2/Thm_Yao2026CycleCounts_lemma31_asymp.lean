-- Prove2me | Theorems.hex_21.hex_e2.Thm_Yao2026CycleCounts_lemma31_asymp
-- name    : Yao2026CycleCounts.lemma31_asymp
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:29.53995+00:00
-- url     : https://prove2.me/theorems/21e25301-0771-5583-a38b-4198318b6e5e
-- title:
--   Lemma 3.1(c): a(m) = A_alpha m^(alpha-1) + O(1/m)
-- statement:
--   For 0 < alpha < 1 there is C with |a(m) - A_alpha m^(alpha-1)| <= C/m for all m >= 1.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, Lemma 3.1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem lemma31_asymp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      |aInt α m - Aconst α * (m : ℝ) ^ (α - 1)| ≤ C / m := by
  sorry

end Yao2026CycleCounts
