-- Prove2me | Theorems.hex_3b.hex_56.Thm_WoodallGCD_tau4_rho3_chain4_direct_closure
-- name    : WoodallGCD.tau4_rho3_chain4_direct_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:44:50.101484+00:00
-- url     : https://prove2.me/theorems/3b569355-f110-5161-9292-054fda77fa4c
-- title:
--   Tau4 rho3 chain4 direct closure: Theorem 22: Exact `(4, 3)` direct 4-cut closure — for EVERY `d₀, d₁, d₂, d₃ : Int`
-- statement:
--   Theorem 22: Exact `(4, 3)` direct 4-cut closure — for EVERY `d₀, d₁, d₂, d₃ : Int`
--       with `d₀ + d₁ + d₂ + d₃ = 3`, `max(1 - d₂ - 2d₁, 1 - d₃ - 2d₂, 1 - d₀ - 2d₃, 1 - d₁ - 2d₀) ≥ 0`!
--       Proof: If all four were ≤ -1, then `2d₁+d₂, 2d₂+d₃, 2d₃+d₀, 2d₀+d₁` are all ≥ 2 and sum to 9,
--       forcing one to be 3 and three to be 2, which forces `15 * d_k = 18`, impossible in `Int`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.tau4_rho3_chain4_direct_closure` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L633-L661

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.tau4_rho3_chain4_direct_closure (d0 d1 d2 d3 : Int) (hsum : d0 + d1 + d2 + d3 = 3) :
    (1 - d2 - 2 * d1 ≥ 0) ∨ (1 - d3 - 2 * d2 ≥ 0) ∨
    (1 - d0 - 2 * d3 ≥ 0) ∨ (1 - d1 - 2 * d0 ≥ 0) := by sorry
