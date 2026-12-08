-- Prove2me | Theorems.hex_05.hex_28.Thm_RRV16_theorem_6_5
-- name    : RRV16.theorem_6_5
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:31:57.592068+00:00
-- url     : https://prove2.me/theorems/05280968-4fe7-5dea-8f6e-abd4539017d7
-- title:
--   Theorem 6.5 — Advanced privacy odometer
-- statement:
--   For $n\ge2$ and $0<\delta<1/e$, use Equation (11) when the realized squared-parameter sum $V$ lies in $[1/n^2,1]$, including the endpoints, and Equation (12) otherwise. At every finite horizon the resulting odometer bounds absolute privacy loss except with probability at most $\delta$.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §6, Theorem 6.5, Equations (11)–(12). https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

namespace RRV16

theorem theorem_6_5 (k n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) :
    IsOdometer k δ (fun es => ↑(advancedOdometer n δ es)) := by sorry

end RRV16
