-- Prove2me | Theorems.hex_14.hex_b0.Thm_RamanujanLostNotebook_PartI_corollary_6_2_10
-- name    : RamanujanLostNotebook.PartI.corollary_6_2_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:03.837923+00:00
-- url     : https://prove2.me/theorems/14b0faf4-f7b9-47ad-892e-78e62f0e35db
-- title:
--   Special continued fraction 10
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. For |q|<1, with the explicit parameter regularity where applicable, the fraction with d₀=1, dₙ=1 and uₙ given by (n ↦ if n % 2 = 1 then q^(2·n - 1) else q^n + q^(2·n - 1)) converges; its value, multiplied by 1, is Q∞ (-q^3) (q^4) / Q∞ (-q) (q^4). Exact assumptions: |q| < 1. Differs from the printed source: We make the chapter’s inherited |q|<1 condition explicit. Independent pre-compile audit: Product quotient and alternating numerator pattern agree; residual ≤ 6.82e-111.
--
--   **Discrepancy from the printed source.** We make the chapter’s inherited |q|<1 condition explicit. Independent pre-compile audit: Product quotient and alternating numerator pattern agree; residual ≤ 6.82e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.10, p. 156, eq. (6.2.42).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem corollary_6_2_10 (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => if n % 2 = 1 then q ^ (2 * n - 1) else q ^ n + q ^ (2 * n - 1))) (fun _ => 1)
      (qPochInf (-q ^ 3) (q ^ 4) / qPochInf (-q) (q ^ 4)) := by sorry
end RamanujanLostNotebook.PartI
