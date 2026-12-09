-- Prove2me | Theorems.hex_02.hex_de.Thm_HKOT23_FiniteDecoder_word_program_polynomial_growth
-- name    : HKOT23.FiniteDecoder.word_program_polynomial_growth
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:24.702878+00:00
-- url     : https://prove2.me/theorems/02de8383-9d7e-5279-82a6-532d65f71523
-- title:
--   Explicit polynomial bounds for the HKOT fixed-point program
-- statement:
--   Bound the precision and word length cubically in the parameter envelope and bound the lowered circuit size by a fixed polynomial of the input envelope.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

open Classical in
theorem HKOT23.FiniteDecoder.word_program_polynomial_growth (Z X : ℝ) (hZ : 1 ≤ Z) (hXZ : Z ≤ X)
    (b h L f v d m gates : ℕ)
    (hb : (b:ℝ) ≤ Z) (hh : (h:ℝ) ≤ Z)
    (hL : (L:ℝ) ≤ Z) (hf : (f:ℝ) ≤ Z) (hv : (v:ℝ) ≤ Z)
    (hd : (d:ℝ) ≤ X) (hm : (m:ℝ) ≤ X) (hgates : (gates:ℝ) ≤ X) :
    let g := f+1+2*((b+4)*L)
    let e := b+2+h+g
    let p := (1+b+e)*v
    let r := 8+6*L+f+h+b+e+2*p
    let q := (f+h)*v
    let length : ℕ := 7+m*(L*2*d*d*(2*gates)+9*d^3*L+26*d*d)+2*d*d*(m+2) +
      (9*d^3*v + d*(4*d) + (2*d+3)*d) + 2*d
    2*(r:ℝ)+(q:ℝ) ≤ 300*Z^3 ∧
      3*(3+64*(2*(r:ℝ)+1)^2*length)+2*((2*(d:ℝ))*(2*(r:ℝ))) ≤ 1000000000*X^11 := by sorry
