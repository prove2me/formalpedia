-- Prove2me | Theorems.hex_32.hex_c9.Thm_Sublemma_NumberTheory_exists_bigPrime_dvd
-- name    : Sublemma.NumberTheory.exists_bigPrime_dvd
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T16:15:49.738235+00:00
-- url     : https://prove2.me/theorems/32c9c764-1cf8-5d0e-bc3c-1a7fafd22cf2
-- title:
--   Non-smooth numbers have a prime divisor above the cutoff
-- statement:
--   Any non-$y$-smooth natural number $m \le N$ has a prime divisor $p \in (\lfloor y \rfloor, N]$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/SmoothNumbers.lean

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Interval
import Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth

namespace Sublemma.NumberTheory
lemma exists_bigPrime_dvd {y : ℝ} {m N : ℕ} (hm : m ≤ N) (h : ¬ IsSmooth y m) :
    ∃ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, p ∣ m := by sorry
end Sublemma.NumberTheory
