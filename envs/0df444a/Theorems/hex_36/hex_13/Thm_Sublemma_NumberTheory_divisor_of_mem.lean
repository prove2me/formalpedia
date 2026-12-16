-- Prove2me | Theorems.hex_36.hex_13.Thm_Sublemma_NumberTheory_divisor_of_mem
-- name    : Sublemma.NumberTheory.divisor_of_mem
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T15:48:36.331542+00:00
-- url     : https://prove2.me/theorems/3613dce9-d5bd-5bcc-a4f8-47ad4759c819
-- title:
--   Non-unit divisor membership implies divisibility
-- statement:
--   Every element $d \in \text{divisors}(M) \setminus \{1\}$ divides $M$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/CoveringSystems.lean

import Mathlib.NumberTheory.Divisors

namespace Sublemma.NumberTheory
lemma divisor_of_mem {M d : ℕ} (hd : d ∈ M.divisors.erase 1) : d ∣ M := by sorry
end Sublemma.NumberTheory
