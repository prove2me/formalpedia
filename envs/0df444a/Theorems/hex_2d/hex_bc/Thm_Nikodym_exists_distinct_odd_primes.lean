-- Prove2me | Theorems.hex_2d.hex_bc.Thm_Nikodym_exists_distinct_odd_primes
-- name    : Nikodym.exists_distinct_odd_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:56.443785+00:00
-- url     : https://prove2.me/theorems/2dbc6f00-904f-410d-b884-add961108133
-- title:
--   Nikodym: exists distinct odd primes
-- statement:
--   Blueprint M01(d): `2m` pairwise distinct odd primes, indexed as pairs `(ℓⱼ, ℓ'ⱼ)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L78-L96
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L78-L96

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.exists_distinct_odd_primes (m : ℕ) :
    ∃ ℓ ℓ' : Fin m → ℕ,
      (∀ j, (ℓ j).Prime ∧ Odd (ℓ j)) ∧ (∀ j, (ℓ' j).Prime ∧ Odd (ℓ' j)) ∧
        (∀ j, ℓ j ≠ ℓ' j) ∧
          (∀ j k, j ≠ k → ℓ j ≠ ℓ k ∧ ℓ j ≠ ℓ' k ∧ ℓ' j ≠ ℓ' k) := by sorry
