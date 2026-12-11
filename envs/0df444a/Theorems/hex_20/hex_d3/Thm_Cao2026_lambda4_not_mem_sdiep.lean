-- Prove2me | Theorems.hex_20.hex_d3.Thm_Cao2026_lambda4_not_mem_sdiep
-- name    : Cao2026.lambda4_not_mem_sdiep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:02.885049+00:00
-- url     : https://prove2.me/theorems/20d3fca4-0155-58ca-af2c-c45abcce0ecf
-- title:
--   Proposition 2.2: $\Lambda(D_4)\notin\mathrm{SDIEP}_4$
-- statement:
--   The spectrum of $D_4$ is not the spectrum of any $4\times4$ symmetric doubly stochastic matrix.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Proposition 2.2

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lambda4_not_mem_sdiep : Λ4 ∉ SDIEP 4 := by sorry

end Cao2026
