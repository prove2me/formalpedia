-- Prove2me | Theorems.hex_2d.hex_ee.Thm_RamanujanLostNotebook_PartI_entry_6_2_5
-- name    : RamanujanLostNotebook.PartI.entry_6_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:05.408324+00:00
-- url     : https://prove2.me/theorems/2dee1343-c5a4-45d4-90ff-4bb95484af81
-- title:
--   Confluent product-series transformation
-- statement:
--   For complex a,b and |q|<1, with aq^{k+1}≠1 for every k≥0, (aq;q)_∞∑b^n q^{n²}/((q;q)_n(aq;q)_n)=∑(−1)^n∏_{k<n}(a−bq^k)q^{n(n+1)/2}/(q;q)_n. Both series converge. Exact assumptions: |q| < 1; ∀ k, 1 - a·q^(k + 1) ≠ 0. Differs from the printed source: We express the removable factor (b/a;q)_n a^n as ∏_{k<n}(a−bq^k), retaining every complex a, including a=0, and exclude zeros of (aq;q)_n. No totalized division by a is used. The independent pre-compile audit found zero polynomial-form residual at a=0 at q=0.2,0.55,0.3+0.45i; it confirmed that the former a≠0 premise unnecessarily removed this endpoint.
--
--   **Discrepancy from the printed source.** We express the removable factor (b/a;q)_n a^n as ∏_{k<n}(a−bq^k), retaining every complex a, including a=0, and exclude zeros of (aq;q)_n. No totalized division by a is used. The independent pre-compile audit found zero polynomial-form residual at a=0 at q=0.2,0.55,0.3+0.45i; it confirmed that the former a≠0 premise unnecessarily removed this endpoint.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.5, p. 151, eq. (6.2.28).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_6_2_5 (a b q : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ =>
      b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n *
        (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n)
      (qPochInf (a * q) q * ∑' n : ℕ,
        b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) := by sorry
end RamanujanLostNotebook.PartI
