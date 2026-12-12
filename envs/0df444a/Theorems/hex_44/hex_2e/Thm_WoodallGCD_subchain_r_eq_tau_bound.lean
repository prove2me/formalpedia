-- Prove2me | Theorems.hex_44.hex_2e.Thm_WoodallGCD_subchain_r_eq_tau_bound
-- name    : WoodallGCD.subchain_r_eq_tau_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:46:13.167551+00:00
-- url     : https://prove2.me/theorems/442e2d06-37ce-52c9-9772-fb97072f9db5
-- title:
--   Subchain r eq tau bound: Theorem 41: Universal `r = τ` sub-chain bound (`2 ≤ |I| ≤ τ`):
-- statement:
--   Theorem 41: Universal `r = τ` sub-chain bound (`2 ≤ |I| ≤ τ`):
--       even with up to `τ - 2` inactive corners losing `1` each (`τ * m' ≤ τ(τ-1)(τ-2)/2 + (τ - 2)`),
--       integrality of `m'` still forces `2 * m' ≤ (τ - 1) * (τ - 2)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.subchain_r_eq_tau_bound` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L939-L976

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.subchain_r_eq_tau_bound (τ : Nat) (hτ : τ ≥ 3) (m' : Int)
    (havg : (τ : Int) * m' ≤ (((τ * (τ - 1) * (τ - 2)) / 2 : Nat) : Int) + ((τ - 2 : Nat) : Int)) :
    2 * m' ≤ ((τ - 1 : Nat) : Int) * ((τ - 2 : Nat) : Int) := by sorry
