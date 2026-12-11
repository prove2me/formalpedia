-- Prove2me | solution 1 for WignerMomentMagic.dotProd_iabs_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:55:20.94177+00:00
-- url     : https://prove2.me/submissions/9496e9c5-53cd-446f-b619-cdf5b3c7e992

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) :
    dotProd (xs.map iabs) (xs.map (fun x => x * x)) = sumPow 3 (xs.map iabs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, dotProd, sumPow, ipowInt, Int.mul_one, iabs]; rw [ih]
    cases Int.decLt x 0 with
    | isTrue hx => simp only [hx, ↓reduceIte, Int.neg_mul_neg]
    | isFalse hx => simp only [hx, ↓reduceIte]
