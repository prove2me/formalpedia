-- Prove2me | Theorems.hex_06.hex_12.Thm_ExactDFT_subsequential_sub_n_log_n
-- name    : ExactDFT.subsequential_sub_n_log_n
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T18:42:29.617693+00:00
-- url     : https://prove2.me/theorems/0612a737-e17a-5849-8f63-c6edeb95133c
-- title:
--   Sub-n log n gate counts along a subsequence of exact complex DFTs
-- statement:
--   For every c > 0 and every minimum order N₀ ≥ 2, some order n ≥ N₀ has an exact circuit for the unnormalized positive-sign DFT using fewer than c n log₂ n binary linear gates.
-- source:
--   Transfer of the earlier OpenAI ExactFourier comparator theorem from openai/math @ adc7f1241b42e322a6451854ab7e4b4c146bf78a, https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/ExactFourier.lean. Prove2Me proof and predecessor replays by dbenbenn, https://prove2.me/theorems/1b39a049-4e3b-489c-bdd4-2ad9266f4e5c.

import Mathlib
import Definitions.hex_50.hex_e1.Def_ExactFourier
import Definitions.hex_97.hex_95.Def_OAIQWEXF000
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem subsequential_sub_n_log_n :
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, 2 ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧ (s : ℝ) < c * (n : ℝ) * Real.logb 2 (n : ℝ) := by sorry

end ExactDFT
