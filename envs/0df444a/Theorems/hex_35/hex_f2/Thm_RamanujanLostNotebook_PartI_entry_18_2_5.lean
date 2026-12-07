-- Prove2me | Theorems.hex_35.hex_f2.Thm_RamanujanLostNotebook_PartI_entry_18_2_5
-- name    : RamanujanLostNotebook.PartI.entry_18_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:46.22289+00:00
-- url     : https://prove2.me/theorems/35f22c34-5461-40e2-9dc5-966b53c222d6
-- title:
--   Four-triangle Lambert series
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and qψ(q²)^4 = ∑_{n≥0}(2n+1)q^(2n+1)/(1-q^(4n+2)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.5, p. 398, eq. (3.22).

import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_5 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((2 * n + 1 : ℕ) : ℂ) * q ^ (2 * n + 1) / (1 - q ^ (4 * n + 2))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (4 * n + 2)) ≠ 0) ∧
      q * thetaPsi (q ^ 2) ^ 4 = ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
