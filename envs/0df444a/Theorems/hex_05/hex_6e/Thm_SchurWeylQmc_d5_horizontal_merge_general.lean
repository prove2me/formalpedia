-- Prove2me | Theorems.hex_05.hex_6e.Thm_SchurWeylQmc_d5_horizontal_merge_general
-- name    : SchurWeylQmc.d5_horizontal_merge_general
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:06:03.697905+00:00
-- url     : https://prove2.me/theorems/056e6801-6e95-5599-8711-634a728890f5
-- title:
--   D5 horizontal merge general: Exact two-parameter `d = 5` horizontal-merging law on `K_{a,a}` (`a = 2*m + t`, `m >= t >= 1`):
-- statement:
--   Exact two-parameter `d = 5` horizontal-merging law on `K_{a,a}` (`a = 2*m + t`, `m >= t >= 1`):
--       `mu = nu = (m, m, t)`, `lam = (m, m, m, m, 2*t)` gives exact Casimir gain
--       `2*c(m, m, t) - c(m^4, 2*t) = 2*a + t*(2 - t)`.
--       In particular:
--       - `t = 1` (`a = 2*m + 1` odd, ALL `m >= 2`): gain `= 2*a + 1 > 2*a` (infinite odd-`a` persistence!);
--       - `t = 2` (`a = 2*m + 2` even): gain `= 2*a` (exact tie with vertical stacking);
--       - `t >= 3`: gain `< 2*a` (strictly loses to vertical stacking).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.d5_horizontal_merge_general` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L390-L402

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.d5_horizontal_merge_general (m t : Int) :
    let a := 2 * m + t
    let c2_mu := m * (m - 1) + m * (m - 3) + t * (t - 5)
    let c2_lam := m * (m - 1) + m * (m - 3) + m * (m - 5) + m * (m - 7) + (2 * t) * (2 * t - 9)
    2 * c2_mu - c2_lam = 2 * (2 * a + t * (2 - t)) := by sorry
