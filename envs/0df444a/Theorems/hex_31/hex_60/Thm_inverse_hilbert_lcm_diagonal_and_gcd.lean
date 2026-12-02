-- Prove2me | Theorems.hex_31.hex_60.Thm_inverse_hilbert_lcm_diagonal_and_gcd
-- name    : inverse_hilbert_lcm_diagonal_and_gcd
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T01:57:12.492271+00:00
-- url     : https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec
-- title:
--   Diagonal LCM and complementary GCD of the inverse Hilbert matrix
-- statement:
--   For every order n at least two, the least common multiple of the diagonal entries in absolute value equals the least common multiple of all absolute entries of the inverse Hilbert matrix in its classical binomial formula. The gcd of the complementary diagonal factors (2i+1)(L/A_i)^2 is 2n-1 when 2n-1 is prime, and one otherwise. Consequently the diagonal lcm is a square exactly when 2n-1 is composite.
-- source:
--   Companion to the proved square criterion https://prove2.me/theorems/9f824076-64d7-57c8-bbab-a47bf3a690fb . Ricardo Marangoni Brandão Bueno's investigation of the sequence OEIS A111237 (Roger Hui).

import Mathlib

theorem inverse_hilbert_lcm_diagonal_and_gcd (n : ℕ) (hn : 2≤n) :
    let r := n-1
    let s := Finset.range n
    let A (i : ℕ) := n * r.choose i * (n+i).choose i
    let E (ij : ℕ × ℕ) := (ij.1+ij.2+1) * (n+ij.1).choose (r-ij.2) *
      (n+ij.2).choose (r-ij.1) * ((ij.1+ij.2).choose ij.1)^2
    let L := s.lcm A
    let M := (s ×ˢ s).lcm E
    let D := s.lcm (fun i => E (i,i))
    let G := s.gcd (fun i => (2*i+1)*(L/A i)^2)
    D=M ∧ G=(if (2*n-1).Prime then 2*n-1 else 1) ∧ (IsSquare D ↔ ¬(2*n-1).Prime) := by sorry
