-- Prove2me | Theorems.hex_1a.hex_6a.Thm_RamanujanLostNotebook_PartI_corollary_6_2_3
-- name    : RamanujanLostNotebook.PartI.corollary_6_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:38.337828+00:00
-- url     : https://prove2.me/theorems/1a6a9558-cf2c-4b2c-99a8-d4f89da48029
-- title:
--   Special continued fraction 3
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. For |q|<1, with the explicit parameter regularity where applicable, the fraction with d₀=1, dₙ=1 and uₙ given by U 0 b l q converges; its value, multiplied by 1, is G 0 b (l·q) q / G 0 b l q. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0; G 0 b l q ≠ 0; regularCF (U 0 b l q) (n ↦ 1). Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: The `a=0` specialization and ratio orientation agree; residual ≤ 7.49e-111.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: The `a=0` specialization and ratio orientation agree; residual ≤ 7.49e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.3, p. 151, eq. (6.2.26).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem corollary_6_2_3 (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF (ch6MainNum 0 b l q) (fun _ => 1)) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 (ch6MainNum 0 b l q) (fun _ => 1)
      (ch6G 0 b (l * q) q / ch6G 0 b l q) := by sorry
end RamanujanLostNotebook.PartI
