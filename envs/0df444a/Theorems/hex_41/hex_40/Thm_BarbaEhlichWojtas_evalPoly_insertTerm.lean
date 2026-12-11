-- Prove2me | Theorems.hex_41.hex_40.Thm_BarbaEhlichWojtas_evalPoly_insertTerm
-- name    : BarbaEhlichWojtas.evalPoly_insertTerm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:45:49.509019+00:00
-- url     : https://prove2.me/theorems/41406bb1-7950-5657-b0c2-3aac92d6f1e4
-- title:
--   Eval Poly insert Term (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.evalPoly_insertTerm` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L210-L242

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.evalPoly_insertTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (insertTerm m c q) = zEval c * evalMon env m + evalPoly env q := by sorry
