-- Prove2me | Theorems.hex_11.hex_86.Thm_RamanujanLostNotebook_PartI_entry_6_2_3_iii
-- name    : RamanujanLostNotebook.PartI.entry_6_2_3_iii
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:46.830067+00:00
-- url     : https://prove2.me/theorems/1186d72a-5a6e-4019-9173-925ac0d2869b
-- title:
--   Two-parameter alternating continued fraction
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. For λ=0, the finite fractions 1+aq/(1+bq/(1+aq²/(1+⋯))) converge to G(a,b)/G(aq,b). Exact assumptions: |q| < 1; ∀ k, 1 + a·q^(k + 1) ≠ 0; ∀ k, 1 + b·q^(k + 1) ≠ 0; G (a·q) b 0 q ≠ 0; regularCF (U a b 0 q) (n ↦ 1). Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: Printed continued fraction is represented with ordinary continuants; residual ≤ 1.74e-110.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: Printed continued fraction is represented with ordinary continuants; residual ≤ 1.74e-110.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.3, p. 148, eq. (iii).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_2_3_iii (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G (a * q) b 0 q ≠ 0) (hreg : ch6RegularCF (ch6MainNum a b 0 q) (fun _ => 1)) :
    Summable (ch6Term a b 0 q) ∧
    ch6HasCF false 1 (ch6MainNum a b 0 q) (fun _ => 1)
      (ch6G a b 0 q / ch6G (a * q) b 0 q) := by sorry
end RamanujanLostNotebook.PartI
