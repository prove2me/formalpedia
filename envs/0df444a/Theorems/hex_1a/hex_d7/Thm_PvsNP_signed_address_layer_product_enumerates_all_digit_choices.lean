-- Prove2me | Theorems.hex_1a.hex_d7.Thm_PvsNP_signed_address_layer_product_enumerates_all_digit_choices
-- name    : PvsNP.signed_address_layer_product_enumerates_all_digit_choices
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:00.72712+00:00
-- url     : https://prove2.me/theorems/1ad7ba62-d1b6-5d0e-88d3-e95df974dd25
-- title:
--   A signed address product expands every weighted digit choice once
-- statement:
--   In a chain of matrix layers, each layer offers two choices, a signed address contribution and a matrix. Weight each choice by the Laurent monomial with that exponent and sum the two choices in the layer. Multiplying the resulting layers equals the generating matrix obtained by enumerating every choice, adding its signed address contributions, and multiplying its matrices in their original order.
-- source:
--   Laurent-polynomial packing of mixed-order digit programs and phase boundaries.

import Mathlib

theorem PvsNP.signed_address_layer_product_enumerates_all_digit_choices {R I : Type} [CommSemiring R] [Fintype I] [DecidableEq I]
    (layers : List ((ℤ × Matrix I I R) × (ℤ × Matrix I I R))) :
    let attach := fun (a b : ℤ × Matrix I I R) => (a.1 + b.1, a.2 * b.2)
    let pack := fun (p : ℤ × Matrix I I R) =>
      (LaurentPolynomial.T p.1 : LaurentPolynomial R) •
        (LaurentPolynomial.C : R →+* LaurentPolynomial R).mapMatrix p.2
    let choices := layers.foldr (fun layer tail =>
      tail.map (attach layer.1) ++ tail.map (attach layer.2)) [(0, 1)]
    (layers.map (fun layer => pack layer.1 + pack layer.2)).prod = (choices.map pack).sum := by sorry
