-- Prove2me | Theorems.hex_35.hex_65.Thm_RamanujanLostNotebook_PartI_theorem_5_2_2_a
-- name    : RamanujanLostNotebook.PartI.theorem_5_2_2_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:04:07.923982+00:00
-- url     : https://prove2.me/theorems/3565d528-d510-4dd7-a32f-de0fca7be2d2
-- title:
--   Restricted decomposition counts on gcd classes
-- statement:
--   G_r(j) consists of r-element subsets S of {0,…,m−1} whose ordered successive gaps are ≥2, max(S)−min(S)≤m−2, and sum(S) mod m=j; its cardinality counts each subset once. For positive r,m and 0≤j₁,j₂<m, if gcd(r,m) divides j₁−j₂ or j₁+j₂ as integers, then |Gᵣ(j₁)|=|Gᵣ(j₂)|. The indices of each decomposition range from 0 to m−1 and have both linear and circular gaps at least two.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Theorem 5.2.2, p. 128, Theorem 5.2.2.

import Mathlib
import Definitions.hex_f7.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05G
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem theorem_5_2_2_a (r m j1 j2 : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hj1 : j1 < m) (hj2 : j2 < m)
    (h : (Nat.gcd r m : ℤ) ∣ (j1 : ℤ) - (j2 : ℤ) ∨
      (Nat.gcd r m : ℤ) ∣ (j1 : ℤ) + (j2 : ℤ)) :
    (ch05G m r j1).card = (ch05G m r j2).card := by sorry
end RamanujanLostNotebook.PartI
