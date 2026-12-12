-- Prove2me | Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
-- name    : WoodallGCD.ite_eq_left_dec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:44:33.158654+00:00
-- url     : https://prove2.me/theorems/09c67b67-76bb-5207-85ae-74cd56a56874
-- title:
--   Ite eq left dec (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.ite_eq_left_dec` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L489-L493

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.ite_eq_left_dec {α : Type} {p : Prop} [h : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by sorry
