-- Prove2me | Theorems.hex_31.hex_a8.Thm_TwistedTorusDoubleLoopCore_lam0OddOdd_formula
-- name    : TwistedTorusDoubleLoopCore.lam0OddOdd_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:35:34.827539+00:00
-- url     : https://prove2.me/theorems/31a8c23b-406b-5d64-8591-3bde24123e47
-- title:
--   Lam0 Odd Odd formula: Check that 4 * lam0OddOdd p r = (q + m) * (q * m - 1) for q = 2p+1, m = 2r+1
-- statement:
--   Check that 4 * lam0OddOdd p r = (q + m) * (q * m - 1) for q = 2p+1, m = 2r+1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusDoubleLoopCore.lam0OddOdd_formula` from `src/lean/TwistedTorusDoubleLoopCore.lean` (`ARR-2026-5FZEKVPNNE84ERQW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean#L33-L50

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem TwistedTorusDoubleLoopCore.lam0OddOdd_formula (p r : Nat) :
    4 * lam0OddOdd p r = (2 * p + 1 + (2 * r + 1)) * ((2 * p + 1) * (2 * r + 1) - 1) := by sorry
