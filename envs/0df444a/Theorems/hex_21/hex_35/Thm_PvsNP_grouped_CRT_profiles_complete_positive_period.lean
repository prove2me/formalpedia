-- Prove2me | Theorems.hex_21.hex_35.Thm_PvsNP_grouped_CRT_profiles_complete_positive_period
-- name    : PvsNP.grouped_CRT_profiles_complete_positive_period
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T02:34:34.643215+00:00
-- url     : https://prove2.me/theorems/2135e1d8-e609-5f0d-800a-b4582ccce11e
-- title:
--   Grouped CRT patterns occur in one positive period, and full profiles are distinct
-- statement:
--   Take positive pairwise coprime moduli p_i and nonnegative widths b_i with p_i≥2^b_i. As a positive integer x ranges from 1 through the product P of the moduli, the low b_i bits of x modulo p_i realize every joint bit pattern. The full residue vectors on this range give exactly P distinct profiles.
--
--   The joint surjectivity permits grouping many Boolean choices in a single residue. Counting the full profiles gives a separate lower bound on representations that store a literal observation word.
-- source:
--   Grouped CRT reduces subexponential CNF verification to the two-marker frontier, section Moduli and the assignment map, recorded-diagonal-two-marker-crt-unsat.md. Count of full profiles: Axis-return grammars can be large with only two marker heads, recorded-diagonal-two-marker-crt-grammar.md.

import Mathlib

set_option autoImplicit false
open scoped BigOperators

theorem PvsNP.grouped_CRT_profiles_complete_positive_period {k : ℕ} (modulus width : Fin k → ℕ)
    (fits : ∀ i, 2 ^ width i ≤ modulus i)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j))) :
    let period := ∏ i, modulus i
    (∀ pattern : (i : Fin k) → Fin (2 ^ width i),
      ∃ x : ℕ, 0 < x ∧ x ≤ period ∧
        ∀ i, (x % modulus i) % (2 ^ width i) = (pattern i).val) ∧
    ((Finset.Icc 1 period).image (fun x => List.ofFn (fun i => x % modulus i))).card = period := by sorry
