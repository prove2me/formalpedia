-- Prove2me | Theorems.hex_3f.hex_27.Thm_WoodallGCD_cyclic_predecessor_sum_nonneg_selective
-- name    : WoodallGCD.cyclic_predecessor_sum_nonneg_selective
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:47:24.183655+00:00
-- url     : https://prove2.me/theorems/3f2792b4-8ce7-5e7d-8dba-f98463c531a2
-- title:
--   Cyclic predecessor sum nonneg selective: Theorem 40: Selective cyclic predecessor-pairing theorem for arbitrary sub-chains `2 ≤ |I| ≤ τ`:
-- statement:
--   Theorem 40: Selective cyclic predecessor-pairing theorem for arbitrary sub-chains `2 ≤ |I| ≤ τ`:
--       if every `i < τ` satisfies EITHER `t i ≥ 0` (inactive zero-sink corner) OR
--       `(τ - 1) * t i + t ((i + τ - 1) % τ) ≥ -(τ - 2)` (active or positive-sink corner),
--       then `∑_{i=0}^{τ-1} t i ≥ 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.cyclic_predecessor_sum_nonneg_selective` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L900-L937

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.cyclic_predecessor_sum_nonneg_selective (τ : Nat) (hτ : τ ≥ 3) (t : Nat → Int)
    (hrec : ∀ i, i < τ →
      t i ≥ 0 ∨ ((τ - 1 : Nat) : Int) * t i + t ((i + τ - 1) % τ) ≥ -((τ - 2 : Nat) : Int)) :
    sumFin τ t ≥ 0 := by sorry
