-- Prove2me | Theorems.hex_03.hex_21.Thm_BarbaEhlichWojtas_t31_barba_n13_exact_bounds
-- name    : BarbaEhlichWojtas.t31_barba_n13_exact_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:45:14.83514+00:00
-- url     : https://prove2.me/theorems/0321e375-337b-56f9-8d9b-b24438f9c35c
-- title:
--   T31 barba n13 exact bounds (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.t31_barba_n13_exact_bounds` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L685-L689

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.t31_barba_n13_exact_bounds :
    -- ||Q_13||_1 = 5 + 24 sqrt(3) < 13 sqrt(13)
    -- Square: 25 + 1728 + 240 sqrt(3) = 1753 + 240 sqrt(3) vs 2197 <=> 240 sqrt(3) < 444 <=> 57600*3 = 172800 < 197136 = 444^2
    (240 : Int) * 240 * 3 < 444 * 444 ∧ (2197 : Int) - 1753 = 444 ∧ (12 : Int) * 12 + 25 = 169 := by sorry
