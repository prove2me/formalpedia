-- Prove2me | Theorems.hex_1b.hex_4b.Thm_Cao2026_d4_ds
-- name    : Cao2026.d4_ds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-07T13:29:50.620884+00:00
-- url     : https://prove2.me/theorems/1b4b480b-cb28-571a-9f23-8853090e6301
-- title:
--   $D_4$ is doubly stochastic
-- statement:
--   $D_4=A_4/20$ is doubly stochastic.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Section 2, after (1)

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem d4_ds : D4 ∈ doublyStochastic ℝ (Fin 4) := by sorry

end Cao2026
