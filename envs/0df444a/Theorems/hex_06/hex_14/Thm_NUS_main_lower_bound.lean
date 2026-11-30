-- Prove2me | Theorems.hex_06.hex_14.Thm_NUS_main_lower_bound
-- name    : NUS.main_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:30:21.217059+00:00
-- url     : https://prove2.me/theorems/061480a0-e066-4957-915b-45a76446257b
-- title:
--   NUS: main lower bound
-- statement:
--   The strengthened setwise form of **Theorem 1.2**.  There is an absolute constant
--   `c > 0` such that, for every sufficiently large prime `p`, every set `A ⊆ 𝔽_p` with
--   `|A| ≥ 2` having no unique sum satisfies
--   `|A| ≥ c (log p / log log p)²`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L139-L158
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L139-L158

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.main_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, Fact p.Prime → p₀ ≤ p →
      ∀ A : Finset (ZMod p), 2 ≤ A.card → HasNoUniqueSum A →
        c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ A.card := by sorry
