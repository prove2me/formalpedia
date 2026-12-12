-- Prove2me | Theorems.hex_36.hex_27.Thm_IsingPottsLadderV4_ladder_rung_symmetry_and_strict_monotonicity
-- name    : IsingPottsLadderV4.ladder_rung_symmetry_and_strict_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:05.441265+00:00
-- url     : https://prove2.me/theorems/3627b276-3c53-5891-b93b-f1cf19581a5b
-- title:
--   Ladder rung symmetry and strict monotonicity
-- statement:
--   Theorem 4d (Exact Rung Sign-Inversion Symmetry `K_perp ↔ -K_perp`, Axis-of-Symmetry Bound & Strict Monotonicity):
--       For `x = xn/xd > 1`, `1 <= y1 = yn1/yd1 < y2 = yn2/yd2`, and ANY `u = un/ud > coth(2*K_par)`:
--       1. Exact `K_perp ↔ -K_perp` invariance of `pEvenHom`.
--       2. Positive scaling factor `0 < yd1 * yd2` AND axis of symmetry of `qRatioHom(y2; ·)` satisfies
--          `u_sym(y2) = ((yn2 + yd2)/(2*yn2)) * coth(2*K_par) <= coth(2*K_par) < u`!
--       3. Strict positivity `0 < yd1 * qRatioHom(y2, u) - yd2 * qRatioHom(y1, u)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.ladder_rung_symmetry_and_strict_monotonicity` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L998-L1045

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.ladder_rung_symmetry_and_strict_monotonicity
    (xn xd yn1 yd1 yn2 yd2 un ud : Int)
    (hxd : 0 < xd) (hx : xd < xn)
    (hyd1 : 0 < yd1) (hy1 : yd1 ≤ yn1)
    (hyd2 : 0 < yd2) (hy2 : yd2 ≤ yn2)
    (hy_inc : yn1 * yd2 < yn2 * yd1)
    (hud : 0 < ud)
    (hu_gt : ud * (xn * xn + xd * xd) < un * (xn * xn - xd * xd)) :
    (∀ lam, pEvenHom xn xd yd1 yn1 lam = pEvenHom xn xd yn1 yd1 lam) ∧
    0 < yd1 * yd2 ∧
    (yn2 + yd2) * (xn * xn + xd * xd) ≤ 2 * yn2 * (xn * xn + xd * xd) ∧
    0 < yd1 * qRatioHom xn xd yn2 yd2 un ud - yd2 * qRatioHom xn xd yn1 yd1 un ud := by sorry
