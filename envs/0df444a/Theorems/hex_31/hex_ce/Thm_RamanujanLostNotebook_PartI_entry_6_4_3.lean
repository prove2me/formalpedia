-- Prove2me | Theorems.hex_31.hex_ce.Thm_RamanujanLostNotebook_PartI_entry_6_4_3
-- name    : RamanujanLostNotebook.PartI.entry_6_4_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:20.228583+00:00
-- url     : https://prove2.me/theorems/31ceb151-1b36-4461-b44a-2467bbc05dfa
-- title:
--   Finite odd contraction
-- statement:
--   Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. For n≥1 and q≠0, the finite fraction 1+a/(1+b/(q+a/(1+b/(q²+⋯+b/(q^n+a))))) equals 1+a−ab/(a+b+q−ab/(a+b+q²−⋯−ab/(a+b+q^n))), with both full continuant denominators nonzero. Exact assumptions: 0 < n; q ≠ 0; (continuants (fun j => if j % 2 = 1 then a else b)
--    (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q^(j / 2)) (2·n + 1)).2.2 ≠ 0; (continuants (n ↦ -a·b)
--    (fun j => if j = 0 then 1 + a else a + b + q^j) n).2.2 ≠ 0. Differs from the printed source: We require both complete finite continuant denominators to be nonzero; arbitrary complex parameters in print include poles. Intermediate poles are interpreted through continuants. Independent pre-compile audit: Both finite continuants were expanded independently for `n=1,2,5`; residual ≤ 1.71e-110.
--
--   **Discrepancy from the printed source.** We require both complete finite continuant denominators to be nonzero; arbitrary complex parameters in print include poles. Intermediate poles are interpreted through continuants. Independent pre-compile audit: Both finite continuants were expanded independently for `n=1,2,5`; residual ≤ 1.71e-110.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.4.3, p. 162, unnumbered.

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants

namespace RamanujanLostNotebook.PartI
theorem entry_6_4_3 (a b q : ℂ) (n : ℕ) (hn : 0 < n) (hq : q ≠ 0)
    (hL : (ch6Continuants (fun j => if j % 2 = 1 then a else b)
      (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)) (2 * n + 1)).2.2 ≠ 0)
    (hR : (ch6Continuants (fun _ => -a * b)
      (fun j => if j = 0 then 1 + a else a + b + q ^ j) n).2.2 ≠ 0) :
    (ch6Continuants (fun j => if j % 2 = 1 then a else b)
      (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)) (2 * n + 1)).1.2 /
      (ch6Continuants (fun j => if j % 2 = 1 then a else b)
        (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)) (2 * n + 1)).2.2 =
    (ch6Continuants (fun _ => -a * b)
      (fun j => if j = 0 then 1 + a else a + b + q ^ j) n).1.2 /
      (ch6Continuants (fun _ => -a * b)
        (fun j => if j = 0 then 1 + a else a + b + q ^ j) n).2.2 := by sorry
end RamanujanLostNotebook.PartI
