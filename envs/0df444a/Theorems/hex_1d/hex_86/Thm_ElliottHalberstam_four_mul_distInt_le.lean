-- Prove2me | Theorems.hex_1d.hex_86.Thm_ElliottHalberstam_four_mul_distInt_le
-- name    : ElliottHalberstam.four_mul_distInt_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:32:57.505432+00:00
-- url     : https://prove2.me/theorems/1d8684a4-1c39-5039-9c6e-a75eb70dcd33
-- title:
--   |e(x) − 1| ≥ 4‖x‖
-- statement:
--   For every real $x$,
--   $$4\,\|x\| \le |e(x) - 1|,$$
--   where $e(x) = e^{2\pi i x}$ and $\|x\|$ is the distance from $x$ to the nearest integer.
--
--   _Role:_ the basic lower bound behind the Dirichlet kernel estimate in the large sieve.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L63-L93

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.four_mul_distInt_le (x : ℝ) : 4 * distInt x ≤ ‖eC x - 1‖ := by sorry
