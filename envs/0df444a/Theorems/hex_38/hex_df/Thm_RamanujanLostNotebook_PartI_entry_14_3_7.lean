-- Prove2me | Theorems.hex_38.hex_df.Thm_RamanujanLostNotebook_PartI_entry_14_3_7
-- name    : RamanujanLostNotebook.PartI.entry_14_3_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:48:05.056058+00:00
-- url     : https://prove2.me/theorems/38df8076-9759-4a0f-817f-a74a01de3719
-- title:
--   Cubic-root weighted product as an exponential integral
-- statement:
--   For 0<q<1 and ω=exp(2πi/3), ∏_{n≥1}((1−q^nω)/(1−q^nω²))^n=exp(−(ω−ω²)∫₀^q f(−t³)⁹/f(−t)³ dt). The product converges, all factor denominators are nonzero, and the complex-valued integral exists.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.7, p. 322.

import Mathlib
import Definitions.hex_1e.hex_2a.Def_RamanujanLostNotebook_PartI_ch14_ch14Omega
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_3_7 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) * ch14Omega ^ 2 ≠ 0) ∧
    Multipliable (fun n : ℕ => ((1 - (q : ℂ) ^ (n + 1) * ch14Omega) /
      (1 - (q : ℂ) ^ (n + 1) * ch14Omega ^ 2)) ^ (n + 1)) ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 q → eulerF (t : ℂ) ≠ 0) ∧
    IntervalIntegrable (fun t : ℝ => eulerF ((t : ℂ) ^ 3) ^ 9 / eulerF (t : ℂ) ^ 3) MeasureTheory.volume 0 q ∧
    (∏' n : ℕ, ((1 - (q : ℂ) ^ (n + 1) * ch14Omega) /
      (1 - (q : ℂ) ^ (n + 1) * ch14Omega ^ 2)) ^ (n + 1)) =
      Complex.exp (-(ch14Omega - ch14Omega ^ 2) *
        ∫ t in (0 : ℝ)..q, eulerF ((t : ℂ) ^ 3) ^ 9 / eulerF (t : ℂ) ^ 3) := by sorry
end RamanujanLostNotebook.PartI
