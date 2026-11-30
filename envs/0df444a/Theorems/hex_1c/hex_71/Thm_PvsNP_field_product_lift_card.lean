-- Prove2me | Theorems.hex_1c.hex_71.Thm_PvsNP_field_product_lift_card
-- name    : PvsNP.field_product_lift_card
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:02:28.18746+00:00
-- url     : https://prove2.me/theorems/1c71ff4f-db9f-477b-a588-bbbb9a51d562
-- title:
--   Support size of a field-product test lift
-- statement:
--   Take a function into a finite field and a Boolean test that rejects zero. The number of pairs where the test accepts the product of a field element and the function value equals the number of nonzero function values counted over their inputs times the number of field elements accepted by the test.
-- source:
--   The binary support count in a constant-distance field coefficient code.

import Mathlib

theorem PvsNP.field_product_lift_card {U F : Type*} [Fintype U] [Field F] [Fintype F]
    (value : U → F) (test : F → Bool) (zeroTest : test 0 = false) :
    Nat.card {uv : U × F // test (uv.2 * value uv.1) = true} =
      Nat.card {u : U // value u ≠ 0} * Nat.card {v : F // test v = true} := by sorry
