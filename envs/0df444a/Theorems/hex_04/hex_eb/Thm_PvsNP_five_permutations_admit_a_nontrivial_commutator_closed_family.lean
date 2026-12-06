-- Prove2me | Theorems.hex_04.hex_eb.Thm_PvsNP_five_permutations_admit_a_nontrivial_commutator_closed_family
-- name    : PvsNP.five_permutations_admit_a_nontrivial_commutator_closed_family
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:17:02.625547+00:00
-- url     : https://prove2.me/theorems/04eb9704-022b-56f8-a3fa-a570d157201e
-- title:
--   Five-point permutations admit a nontrivial commutator-closed family
-- statement:
--   There is a family of permutations of five points containing a nonidentity element such that every permutation in the family is a commutator of two members of the same family.
-- source:
--   The five-cycle commutator construction in Barrington's theorem. https://doi.org/10.1016/0022-0000(89)90037-8

import Mathlib

theorem PvsNP.five_permutations_admit_a_nontrivial_commutator_closed_family :
    ∃ allowed : Equiv.Perm (Fin 5) → Prop,
      (∃ g, allowed g ∧ g ≠ 1) ∧
      ∀ g, allowed g → ∃ a b, allowed a ∧ allowed b ∧ a * b * a⁻¹ * b⁻¹ = g := by sorry
