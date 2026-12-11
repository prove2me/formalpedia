-- Prove2me | Theorems.hex_0a.hex_70.Thm_Cao2026_rdiep4_ne_sdiep4
-- name    : Cao2026.rdiep4_ne_sdiep4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:14.736989+00:00
-- url     : https://prove2.me/theorems/0a703db2-27bb-5276-9b48-62c5446b3518
-- title:
--   Theorem 1.1 for $n=4$: $\mathrm{RDIEP}_4\ne\mathrm{SDIEP}_4$
-- statement:
--   $\mathrm{RDIEP}_4\ne\mathrm{SDIEP}_4$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Theorem 1.1, case $n=4$ (Proposition 2.2)

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem rdiep4_ne_sdiep4 : RDIEP 4 ≠ SDIEP 4 := by sorry

end Cao2026
