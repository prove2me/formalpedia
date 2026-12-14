-- Prove2me | Theorems.hex_18.hex_49.Thm_RamanujanLostNotebook_PartI_lemma_6_4_1_ii
-- name    : RamanujanLostNotebook.PartI.lemma_6_4_1_ii
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:48.492856+00:00
-- url     : https://prove2.me/theorems/1849805a-a5dd-405a-afdc-ba120a3af804
-- title:
--   q-difference relation ii
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. The defining series converges and P (a·q) b l q = (1 - a·q + b·q)·P (a·q) (b·q) (l·q) q + (a·q + l·q)·P (a·q) (b·q^2) (l·q^2) q. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0. Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Independent pre-compile audit: Coefficients and shifts agree; residual ≤ 9.16e-111.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Independent pre-compile audit: Coefficients and shifts agree; residual ≤ 9.16e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Lemma 6.4.1, p. 160, eq. (ii).

import Mathlib
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_6_4_1_ii (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    ch6P (a * q) b l q = (1 - a * q + b * q) * ch6P (a * q) (b * q) (l * q) q + (a * q + l * q) * ch6P (a * q) (b * q ^ 2) (l * q ^ 2) q := by sorry
end RamanujanLostNotebook.PartI
