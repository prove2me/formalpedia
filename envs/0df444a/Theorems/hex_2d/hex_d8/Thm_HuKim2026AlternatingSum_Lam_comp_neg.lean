-- Prove2me | Theorems.hex_2d.hex_d8.Thm_HuKim2026AlternatingSum_Lam_comp_neg
-- name    : HuKim2026AlternatingSum.Lam_comp_neg
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:55:50.618659+00:00
-- url     : https://prove2.me/theorems/2dd8e5f9-7afd-5c71-bee5-74c7ccadb198
-- title:
--   Equation (5.1): Lambda(f(-x)) = Lambda(f(x+1))
-- statement:
--   For every polynomial f, Lambda(f(-x)) = Lambda(f(x+1)).
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 5, equation (5.1)

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem Lam_comp_neg (f : ℚ[X]) : Lam (f.comp (-X)) = Lam (shift f) := by
  sorry

end HuKim2026AlternatingSum
