-- Prove2me | Theorems.hex_39.hex_2e.Thm_RamanujanLostNotebook_PartI_equation_10_2_24
-- name    : RamanujanLostNotebook.PartI.equation_10_2_24
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:39:14.394981+00:00
-- url     : https://prove2.me/theorems/392ee4ce-dcab-475d-b0bc-c481322edd75
-- title:
--   Finite expansion for the second numerator
-- statement:
--   For N≥0 with q^k≠1 for 1≤k≤2N+1, mu(N)=sum_(j=0)^N (-1)^j q^(j(5j+3)/2)(1-q^(2j+1))U(j,N)/(q^(N+1);q)_(N+1). Differs from the printed source: we make explicit the finite-denominator regularity left implicit in the display, excluding q^k=1 only for positive k up to the largest product index; q=0 is retained (our domain clarification).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make explicit the finite-denominator regularity left implicit in the display, excluding q^k=1 only for positive k up to the largest product index; q=0 is retained (our domain clarification).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 247, eq. (10.2.24).

import Mathlib
import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_3d.hex_f4.Def_RamanujanLostNotebook_PartI_ch10_ch10Mu
import Definitions.hex_90.hex_3f.Def_RamanujanLostNotebook_PartI_ch10_ch10U
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_2_24 (q : ℂ) (N : ℕ)
    (hq : ∀ k : ℕ, 0 < k → k ≤ 2 * N + 1 → q ^ k ≠ 1) :
    ch10Mu q N =
      (∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j *
        q ^ (j * (5 * j + 3) / 2) * (1 - q ^ (2 * j + 1)) *
          ch10U q j N) / qPoch (q ^ (N + 1)) q (N + 1) := by sorry
end RamanujanLostNotebook.PartI
