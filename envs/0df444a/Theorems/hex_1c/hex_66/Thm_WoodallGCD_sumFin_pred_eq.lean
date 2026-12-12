-- Prove2me | Theorems.hex_1c.hex_66.Thm_WoodallGCD_sumFin_pred_eq
-- name    : WoodallGCD.sumFin_pred_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:46:25.188296+00:00
-- url     : https://prove2.me/theorems/1c66f29c-db3a-550e-93ab-ff08abf285d6
-- title:
--   Sum Fin pred eq (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.sumFin_pred_eq` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L237-L248

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sumFin_pred_eq (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) :
    sumFin τ (fun i => t ((i + τ - 1) % τ)) = sumFin τ t := by sorry
