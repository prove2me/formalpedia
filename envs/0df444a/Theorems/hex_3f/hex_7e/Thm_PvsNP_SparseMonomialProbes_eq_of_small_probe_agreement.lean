-- Prove2me | Theorems.hex_3f.hex_7e.Thm_PvsNP_SparseMonomialProbes_eq_of_small_probe_agreement
-- name    : PvsNP.SparseMonomialProbes.eq_of_small_probe_agreement
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T17:39:32.594774+00:00
-- url     : https://prove2.me/theorems/3f7ee3f7-e96b-43ce-895a-58f377a84699
-- title:
--   Small support is determined by its Boolean inclusion parities
-- statement:
--   Two finite families of Boolean supports with fewer than 2^(order+1) points in total are equal whenever the parity of the number of supports containing each probe of size at most order agrees. This gives a finite uniqueness bound for sparse Boolean polynomials probed at assignments with few zero bits.
-- source:
--   The minimum-distance property for Reed–Muller syndromes applied to complements of the variable sets of monomials.

import Mathlib

theorem PvsNP.SparseMonomialProbes.eq_of_small_probe_agreement {Index : Type*} [DecidableEq Index]
    (order : ℕ) (first second : Finset (Finset Index))
    (small : first.card + second.card < 2 ^ (order + 1))
    (agree : ∀ probe : Finset Index, probe.card ≤ order →
      (first.filter (fun point => probe ⊆ point)).card % 2 =
        (second.filter (fun point => probe ⊆ point)).card % 2) :
    first = second := by sorry
