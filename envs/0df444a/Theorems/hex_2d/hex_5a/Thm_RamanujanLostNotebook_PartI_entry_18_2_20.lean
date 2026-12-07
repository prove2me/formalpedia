-- Prove2me | Theorems.hex_2d.hex_5a.Thm_RamanujanLostNotebook_PartI_entry_18_2_20
-- name    : RamanujanLostNotebook.PartI.entry_18_2_20
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:27.314065+00:00
-- url     : https://prove2.me/theorems/2d5a262c-bc00-4b18-9e85-a0ea2fca7a56
-- title:
--   Cubic Euler quotient
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and f(-q)^3/f(-q³)=1-3∑_{n≥1}(n/3)q^n/(1-q^n)+9∑_{n≥1}(n/3)q^(3n)/(1-q^(3n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.20, p. 406, eq. (1.41); (3.71).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_20 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (3 * (n + 1))) ≠ 0) ∧
      eulerF (q ^ 3) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 3) ^ (n + 1)) ∧
      eulerF (q) ^ 3 / eulerF (q ^ 3) = 1 - 3 * (∑' n : ℕ, s1 n) + 9 * (∑' n : ℕ, s2 n) := by sorry
end RamanujanLostNotebook.PartI
