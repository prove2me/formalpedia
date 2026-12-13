-- Prove2me | Theorems.hex_2d.hex_95.Thm_ElliottHalberstam_EPsi_le_trivial
-- name    : ElliottHalberstam.EPsi_le_trivial
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:19.777811+00:00
-- url     : https://prove2.me/theorems/2d9531b8-8a53-5cdb-9d53-ed96d7bcb37c
-- title:
--   The trivial bound for the prime-counting error
-- statement:
--   For $x > 2$ and $q \ge 1$,
--   $$E_\psi(x; q) \le \Big(\frac xq + 1\Big)\log x + \frac{3x\log x}{\sqrt q},$$
--   where $E_\psi(x;q) = \max_{(a,q)=1}\big|\psi(x;q,a) - \psi(x)/\varphi(q)\big|$ (`EPsi`) and $\psi(x;q,a) = \sum_{n \le x,\ n \equiv a \ (q)}\Lambda(n)$.
--
--   _Role:_ handles moduli too large for the Siegel–Walfisz range.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszReduction.lean#L82-L119

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.EPsi_le_trivial {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q) :
    EPsi x q ≤ (x / q + 1) * Real.log x + 3 * x * Real.log x / √(q : ℝ) := by sorry
