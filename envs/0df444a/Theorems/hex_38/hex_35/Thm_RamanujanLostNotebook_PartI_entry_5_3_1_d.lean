-- Prove2me | Theorems.hex_38.hex_35.Thm_RamanujanLostNotebook_PartI_entry_5_3_1_d
-- name    : RamanujanLostNotebook.PartI.entry_5_3_1_d
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:04:49.176067+00:00
-- url     : https://prove2.me/theorems/38357b8e-cc19-4346-a3bf-e54636c7370b
-- title:
--   Finite fraction with an arbitrary final tail
-- statement:
--   Differs from the printed source: We explicitly require every divisor of the finite nested fraction to be nonzero, including 1+η; the print leaves its domain implicit. This is our domain clarification, not an added mathematical identity.
--   Define [u,v]q by [u,0]q=1, [0,v+1]q=0 and [u+1,v+1]q=[u,v]q+q^(v+1)[u,v+1]q; put A_n(a)=sum_{j=0}^{floor((n+1)/2)} a^j q^(j^2)[n-j+1,j]q for n≥0, A_-1=1, A_-2=0. For complex a,q,η and natural n, whenever every nested divisor of 1/(1+aq/(...+aqⁿ/(1+η))) is nonzero, its value equals (Aₙ₋₁(aq)+ηAₙ₋₂(aq))/(Aₙ(a)+ηAₙ₋₁(a)); the latter denominator is also nonzero.
--
--   **Discrepancy from the printed source.** We explicitly require every divisor of the finite nested fraction to be nonzero, including 1+η; the print leaves its domain implicit. This is our domain clarification, not an added mathematical identity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.3.1, p. 134, eq. (iv).

import Mathlib
import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
import Definitions.hex_5b.hex_c8.Def_RamanujanLostNotebook_PartI_ch05_ch05Tail
import Definitions.hex_3c.hex_4f.Def_RamanujanLostNotebook_PartI_ch05_ch05TailDefined
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem entry_5_3_1_d (a q eta : ℂ) (n : ℕ) (h : ch05TailDefined q eta n a) :
    ch05AInt a q (n : ℤ) + eta * ch05AInt a q ((n : ℤ) - 1) ≠ 0 ∧
    ch05Tail q eta n a =
      (ch05AInt (a * q) q ((n : ℤ) - 1) + eta * ch05AInt (a * q) q ((n : ℤ) - 2)) /
        (ch05AInt a q (n : ℤ) + eta * ch05AInt a q ((n : ℤ) - 1)) := by sorry
end RamanujanLostNotebook.PartI
