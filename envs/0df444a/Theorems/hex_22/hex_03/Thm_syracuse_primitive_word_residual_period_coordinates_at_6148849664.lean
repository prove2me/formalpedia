-- Prove2me | Theorems.hex_22.hex_03.Thm_syracuse_primitive_word_residual_period_coordinates_at_6148849664
-- name    : syracuse_primitive_word_residual_period_coordinates_at_6148849664
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-07T15:54:05.462853+00:00
-- url     : https://prove2.me/theorems/2203b68b-6f67-5806-a336-b8096581646c
-- title:
--   Remaining primitive word obstruction at the 6,148,849,664 cutoff
-- statement:
--   Retain every hypothesis of the [residual problem at the 1,241,513,984 cutoff](https://prove2.me/theorems/31e42a4c-297d-4340-9e15-9bed5006f80d) on a primitive word $w$ of positive Syracuse valuations, with length $p=|w|$ and sum $K=\sum w$. Assume in addition that
--
--   $$(p,K)=a\,(111202,176251)+b\,(79335,125743)$$
--
--   for some positive integers $a,b$, so that $p\ge 190{,}537$. Prove that the cycle denominator $2^{K}-3^{p}$ does not divide the Syracuse affine constant of $w$.
--
--   This is an open obligation, not an established cycle exclusion: it is what remains of the cycle branch once every cycle element is known to be at least $6{,}148{,}849{,}664$. Words whose $(p,K)$ is not of this form are excluded by the [period-coordinate theorem at 6,148,849,664](https://prove2.me/theorems/f8c71fe0-345c-5c60-81f0-c55cd5bee713). The hypotheses of the parent are kept verbatim; the new hypothesis implies the coordinate hypotheses of the two previous cutoffs, since $a\,(111202,176251)+b\,(79335,125743)=(2a+b)\,(31867,50508)+(a+b)\,(47468,75235)$ and $(47468,75235)=(31867,50508)+(15601,24727)$. The least admissible pair is $(p,K)=(190537,301994)$.
-- source:
--   Residual child of Prove2me theorem 31e42a4c-297d-4340-9e15-9bed5006f80d (syracuse_primitive_word_residual_period_coordinates_at_1241513984) in the Collatz Conjecture mission; coordinate form after S. Eliahou, Discrete Mathematics 118 (1993), 45-56, Theorem 1.1.

import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_residual_period_coordinates_at_6148849664 (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 7621 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2887463 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤
        syracuseAffineConstant (w.rotate d))
    (hsparse : (w.length = 7621 ∧ w.sum = 12079) ∨ 8286 ≤ w.length)
    (hcandidate : 92011 * (50508 * w.length / 31867 + 1) < 145834 * w.length)
    (hadj : 99991 * (50508 * w.length / 31867 + 1) < 158482 * w.length)
    (htriple : 69866 * (50508 * w.length / 31867 + 1) < 110735 * w.length)
    (hlarge : 73297 * (50508 * w.length / 31867 + 1) < 116173 * w.length)
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 665*a + 10946*b ∧ w.sum = 1054*a + 17349*b ∧ 2*a < 15*b ∧ 10*b < 3*a)
    (hunbalanced : ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum)
    (hcoords247 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 15601*b ∧ w.sum = 50508*a + 24727*b)
    (hcoords1241 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 47468*b ∧ w.sum = 50508*a + 75235*b)
    (hcoords6148 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
