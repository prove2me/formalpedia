-- Prove2me | Theorems.hex_30.hex_e7.Thm_HuKim2026AlternatingSum_branches
-- name    : HuKim2026AlternatingSum.branches
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:51:33.930196+00:00
-- url     : https://prove2.me/theorems/30e7cc07-ffd6-547d-994e-90e2fd4edd68
-- title:
--   Remark 2.2: the two branches
-- statement:
--   For every m (including m = 0): if m is even then 2 S_m(f) = Lambda(f) - g(m); if m is odd then 2 S_m(f) = Lambda(f) + g(m).
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 2, Remark 2.2

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem branches (f : ℚ[X]) (m : ℕ) :
    (Even m → 2 * S m f = Lam f - (avgInv f).eval (m : ℚ)) ∧
      (Odd m → 2 * S m f = Lam f + (avgInv f).eval (m : ℚ)) := by
  sorry

end HuKim2026AlternatingSum
