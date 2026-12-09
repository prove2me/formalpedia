-- Prove2me | Theorems.hex_21.hex_e7.Thm_RamanujanLostNotebook_PartI_entry_6_6_3_expansion
-- name    : RamanujanLostNotebook.PartI.entry_6_6_3_expansion
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:03:13.864658+00:00
-- url     : https://prove2.me/theorems/21e78748-e996-45a7-b497-c4a90e7da529
-- title:
--   Displayed expansion of the algebraic approximation
-- statement:
--   The positive-real radical formula f has the eleven inverse-power coefficients in the displayed expansion of f; the error after a^(−11) is O(a^(−12)) as a→+∞. The coefficients are [1, -1, 2, -6, 21, -79, 311, -1265, 5275, -22431, 96900]. Here f(a)=2/(a−1+√((a+1)(a+5))) and g(a)=1/((a−1+√((a+1)(a+5)))/2+((a+3−√((a+1)(a+5)))/(a−1+√((a+1)(a+5))))³). Differs from the printed source: We encode the eleven printed terms as a finite prefix with O(a^(−12)), not an unprinted full coefficient sequence. Independent pre-compile audit: All eleven coefficients of `f` were extracted independently and agree.
--
--   **Discrepancy from the printed source.** We encode the eleven printed terms as a finite prefix with O(a^(−12)), not an unprinted full coefficient sequence. Independent pre-compile audit: All eleven coefficients of `f` were extracted independently and agree.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.3, p. 167, eq. (6.6.8).

import Mathlib
import Definitions.hex_05.hex_96.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxF
import Definitions.hex_c7.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6FExpansion

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_3_expansion  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      |ch6ApproxF a - ch6FExpansion a| ≤ C / a ^ 12 := by sorry
end RamanujanLostNotebook.PartI
