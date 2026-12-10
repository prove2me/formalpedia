-- Prove2me | Theorems.hex_35.hex_6e.Thm_RamanujanLostNotebook_PartI_corollary_6_2_8
-- name    : RamanujanLostNotebook.PartI.corollary_6_2_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:43.616049+00:00
-- url     : https://prove2.me/theorems/356eb160-0188-4049-bb02-3b993ae0145c
-- title:
--   Special continued fraction 8
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. For |q|<1, with the explicit parameter regularity where applicable, the fraction with d₀=1, dₙ=1 and uₙ given by (n ↦ if n % 2 = 1 then q^n + q^(2·n) else q^(2·n)) converges; its value, multiplied by 1, is Q∞ q (q^8)·Q∞ (q^7) (q^8) / (Q∞ (q^3) (q^8)·Q∞ (q^5) (q^8)). Exact assumptions: |q| < 1. Differs from the printed source: We make the chapter’s inherited |q|<1 condition explicit. Independent pre-compile audit: Alternating numerator pattern and four products agree; residual ≤ 9.98e-111.
--
--   **Discrepancy from the printed source.** We make the chapter’s inherited |q|<1 condition explicit. Independent pre-compile audit: Alternating numerator pattern and four products agree; residual ≤ 9.98e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.8, p. 154, eq. (6.2.38).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem corollary_6_2_8 (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => if n % 2 = 1 then q ^ n + q ^ (2 * n) else q ^ (2 * n))) (fun _ => 1)
      (qPochInf q (q ^ 8) * qPochInf (q ^ 7) (q ^ 8) / (qPochInf (q ^ 3) (q ^ 8) * qPochInf (q ^ 5) (q ^ 8))) := by sorry
end RamanujanLostNotebook.PartI
