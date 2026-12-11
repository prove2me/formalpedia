-- Prove2me | Theorems.hex_20.hex_59.Thm_Cao2026_prop22
-- name    : Cao2026.prop22
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:45:13.848459+00:00
-- url     : https://prove2.me/theorems/2059b627-9edd-5e67-a540-e3131f781986
-- title:
--   Proposition 2.2: no symmetric doubly stochastic matrix has the power sums of $D_4$
-- statement:
--   No $4\times4$ symmetric doubly stochastic real matrix $S$ has $(\operatorname{tr}S,\operatorname{tr}S^2,\operatorname{tr}S^3)=(6/5,117/50,81/125)$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Proposition 2.2

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem prop22 (S : Matrix (Fin 4) (Fin 4) ℝ) (hDS : S ∈ doublyStochastic ℝ (Fin 4))
    (hsym : S.IsSymm) :
    ¬ (S.trace = 6 / 5 ∧ (S ^ 2).trace = 117 / 50 ∧ (S ^ 3).trace = 81 / 125) := by sorry

end Cao2026
