-- Prove2me | solution 1 for FunctionalBatchCodes.T07_two_layer_affine_recovery_f4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:16:05.625362+00:00
-- url     : https://prove2.me/submissions/8aae9553-22c0-4fd8-9bdc-dd00893b22f1

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ alpha beta c x y : Fin 4,
      alpha ≠ 0 → beta ≠ 0 → alpha ≠ beta → c ≠ 0 → c ≠ 1 →
      let c1 := f4Add 1 c
      let sig_coord := f4Mul (f4Mul alpha (f4Inv c)) x
      let sig_h := alpha
      let sig2_coord := f4Mul (f4Mul beta (f4Inv c1)) y
      let sig2_h := beta
      let coef1 := f4Mul c (f4Inv alpha)
      let coef2 := f4Mul c1 (f4Inv beta)
      f4Add (f4Mul coef1 sig_coord) (f4Mul coef2 sig2_coord) = f4Add x y ∧
      f4Add (f4Mul coef1 sig_h) (f4Mul coef2 sig2_h) = 1 := by
  decide
