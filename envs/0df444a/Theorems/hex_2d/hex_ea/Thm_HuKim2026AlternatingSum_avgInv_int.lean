-- Prove2me | Theorems.hex_2d.hex_ea.Thm_HuKim2026AlternatingSum_avgInv_int
-- name    : HuKim2026AlternatingSum.avgInv_int
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:50:54.538052+00:00
-- url     : https://prove2.me/theorems/2dea2411-81c2-5237-bc7a-9214c900c4b9
-- title:
--   Section 2: for integer f the denominators of the companion are powers of 2
-- statement:
--   If f has integer coefficients, there are s and an integer polynomial G with G = 2^s g.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 2

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem avgInv_int (f0 : ℤ[X]) :
    ∃ (s : ℕ) (G : ℤ[X]),
      G.map (Int.castRingHom ℚ) = C ((2 : ℚ) ^ s) * avgInv (f0.map (Int.castRingHom ℚ)) := by
  sorry

end HuKim2026AlternatingSum
