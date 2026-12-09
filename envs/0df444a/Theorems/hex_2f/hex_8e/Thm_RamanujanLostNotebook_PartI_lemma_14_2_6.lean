-- Prove2me | Theorems.hex_2f.hex_8e.Thm_RamanujanLostNotebook_PartI_lemma_14_2_6
-- name    : RamanujanLostNotebook.PartI.lemma_14_2_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:22.799257+00:00
-- url     : https://prove2.me/theorems/2f8e8faf-dba0-4e3d-b6c7-53743b45e308
-- title:
--   Rational-term expansion of the cubic eta quotient
-- statement:
--   For complex |q|<1, f(−q)⁹/f(−q³)³=1−9∑_{n≥1}(q^n−q^(2n)−6q^(3n)−q^(4n)+q^(5n))/(1+q^n+q^(2n))³, with absolute convergence and nonzero denominator.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.6, p. 313, eq. (14.2.13).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem lemma_14_2_6 (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF (q ^ 3) ≠ 0 ∧
    HasSum (fun n : ℕ => (q ^ (n + 1) - q ^ (2 * (n + 1)) - 6 * q ^ (3 * (n + 1)) -
        q ^ (4 * (n + 1)) + q ^ (5 * (n + 1))) /
      (1 + q ^ (n + 1) + q ^ (2 * (n + 1))) ^ 3) ((1 - eulerF q ^ 9 / eulerF (q ^ 3) ^ 3) / 9) := by sorry
end RamanujanLostNotebook.PartI
