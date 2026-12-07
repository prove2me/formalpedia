-- Prove2me | Theorems.hex_11.hex_5f.Thm_RamanujanLostNotebook_PartI_entry_6_2_3_ii
-- name    : RamanujanLostNotebook.PartI.entry_6_2_3_ii
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:51.080608+00:00
-- url     : https://prove2.me/theorems/115fc22d-b9c6-43ee-8fd8-1f54f30ca01a
-- title:
--   Two-step ratio recurrence
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). The ratio G(a,b)/G(aq,b) is 1+aq/(1+bq G(aq²,bq)/G(aq,bq)), with every displayed denominator explicitly nonzero. Exact assumptions: |q| < 1; ∀ k, 1 + a·q^(k + 1) ≠ 0; ∀ k, 1 + b·q^(k + 1) ≠ 0; G (a·q) b 0 q ≠ 0; G (a·q) (b·q) 0 q ≠ 0; 1 + b·q·G (a·q^2) (b·q) 0 q / G (a·q) (b·q) 0 q ≠ 0. Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. We require all displayed q-series quotient denominators to be nonzero; convergence remains a conclusion. Independent pre-compile audit: Nested quotient and shifts agree; residual ≤ 1.58e-111.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. We require all displayed q-series quotient denominators to be nonzero; convergence remains a conclusion. Independent pre-compile audit: Nested quotient and shifts agree; residual ≤ 1.58e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.3, p. 148, eq. (ii).

import Mathlib
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_2_3_ii (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G (a * q) b 0 q ≠ 0) (hA : ch6G (a * q) (b * q) 0 q ≠ 0) (hD : 1 + b * q * ch6G (a * q ^ 2) (b * q) 0 q / ch6G (a * q) (b * q) 0 q ≠ 0) :
    Summable (ch6Term a b 0 q) ∧
    ch6G a b 0 q / ch6G (a * q) b 0 q =
      1 + a * q / (1 + b * q * ch6G (a * q ^ 2) (b * q) 0 q / ch6G (a * q) (b * q) 0 q) := by sorry
end RamanujanLostNotebook.PartI
