-- Prove2me | Theorems.hex_22.hex_0f.Thm_PvsNP_horner_remainders_preserve_eval
-- name    : PvsNP.horner_remainders_preserve_eval
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:11:22.721494+00:00
-- url     : https://prove2.me/theorems/220f99c3-cbfd-4d0e-86aa-1a3b44dcc60a
-- title:
--   Reduced Horner updates preserve evaluation at a modulus root
-- statement:
--   Suppose two initial polynomials agree at a point where a given modulus vanishes. After the same Horner digit sequence, reducing one accumulator after each update preserves equality of the final evaluations.
-- source:
--   Conditional one-head signature clock for dense binary geometric rows.

import Mathlib

open Polynomial

theorem PvsNP.horner_remainders_preserve_eval {R F : Type*} [CommRing R] [CommRing F]
    (embed : R →+* F) (x : F) (modulus : R[X])
    (vanishes : modulus.eval₂ embed x = 0)
    (digits : List R) (left right : R[X])
    (same : left.eval₂ embed x = right.eval₂ embed x) :
    (digits.foldl (fun acc bit => (X * acc + C bit) %ₘ modulus) left).eval₂ embed x =
      (digits.foldl (fun acc bit => X * acc + C bit) right).eval₂ embed x := by sorry
