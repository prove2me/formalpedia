-- Prove2me | Theorems.hex_39.hex_f1.Thm_Prove2MeSymmetricFourTileDensity_packing_and_covering_formula
-- name    : Prove2MeSymmetricFourTileDensity.packing_and_covering_formula
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:57:18.340236+00:00
-- url     : https://prove2.me/theorems/39f1107d-1c90-5dd0-9d22-8f25cbb1cea1
-- title:
--   Sharp formulas for both densities and every coprime pair
-- statement:
--   Let 0<a<b be coprime and T={0,a,b,a+b}. With different parities the optimum packing and covering densities both equal 1/4. With both a and b odd, put P=ab+b−a and Q=ab+b+a. The packing density equals (P−1)/(4P) and the covering density equals (Q+1)/(4Q). [Original source](https://arxiv.org/abs/2407.01101) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/symmetric-four-point-density/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/symmetric-four-point-density/LEAN.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/SymmetricFourPointTranslated.lean)
-- source:
--   Natalchenko and Sagdeev, Packing Density of Sets With Only Two Nonmixed Gaps, Conjecture 1, and the 2004 Liu–Zhu packing conjecture, https://arxiv.org/abs/2407.01101

import Definitions.hex_00.hex_26.Def_Prove2MeSymmetricFourTileDensity

open Prove2MeSymmetricFourTileDensity

open scoped BigOperators

theorem Prove2MeSymmetricFourTileDensity.packing_and_covering_formula (a b : ℕ) (ha : 0 < a) (hb : a < b) (hcoprime : Nat.Coprime a b) :
    let T := tile a b
    let P := (a : ℝ)*b+b-a
    let Q := (a : ℝ)*b+b+a
    if Odd a ∧ Odd b then
      packing T = (P-1)/(4*P) ∧ covering T = (Q+1)/(4*Q)
    else packing T = 1/4 ∧ covering T = 1/4 := by sorry
