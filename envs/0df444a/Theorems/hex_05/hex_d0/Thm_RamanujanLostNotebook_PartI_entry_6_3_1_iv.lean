-- Prove2me | Theorems.hex_05.hex_d0.Thm_RamanujanLostNotebook_PartI_entry_6_3_1_iv
-- name    : RamanujanLostNotebook.PartI.entry_6_3_1_iv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:14.637381+00:00
-- url     : https://prove2.me/theorems/05d0ec58-d01b-4294-8b6f-8dd248cba63e
-- title:
--   Three-term relation for g
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). With |q|<1 and nonzero finite denominators, g(b;λ)=(1−b)g(b;λq)+(b+λq)g(b;λq²), and its defining series converges. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0. Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Independent pre-compile audit: Linear q-difference formula agrees, including `a=0`; residual ≤ 1.46e-111.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Independent pre-compile audit: Linear q-difference formula agrees, including `a=0`; residual ≤ 1.46e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (iv).

import Mathlib
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_3_1_iv (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term 0 b l q) ∧
    ch6G 0 b l q = (1 - b) * ch6G 0 b (l * q) q + (b + l * q) * ch6G 0 b (l * q ^ 2) q := by sorry
end RamanujanLostNotebook.PartI
