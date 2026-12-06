-- Prove2me | Theorems.hex_1c.hex_41.Thm_PvsNP_TwoMarkerPrimePackingBudget_packed_value_size_le
-- name    : PvsNP.TwoMarkerPrimePackingBudget.packed_value_size_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T02:41:34.459273+00:00
-- url     : https://prove2.me/theorems/1c41d9df-9bbb-5490-b74b-42b04be307d8
-- title:
--   A checked padding budget bounds the bit length of a packed tape word
-- statement:
--   Let a finite set of virtual tape cells have natural-number radices, and let each cell store a nonnegative exponent at most A. Let W be the sum of the radix bit lengths, using zero bits for zero. Suppose W≤h² and h is at most the bit length of a padding length L, where L≤N. Then the product of the radices to their respective stored exponents has bit length at most A(floor(log₂(N))+1)²+1, where the natural-number logarithm of zero is zero. The estimate applies to arbitrary radices.
-- source:
--   Padded two-permanent-marker simulation of deterministic bounded work space, section Validation and worst-case clock.

import Mathlib

set_option autoImplicit false

theorem PvsNP.TwoMarkerPrimePackingBudget.packed_value_size_le {ι : Type*} (cells : Finset ι) (width symbol : ι → ℕ)
    (maxSymbol h padding inputLength : ℕ)
    (symbols : ∀ i ∈ cells, symbol i ≤ maxSymbol)
    (widthBits : (∑ i ∈ cells, (width i).size) ≤ h^2)
    (checkedPadding : h ≤ padding.size) (paddingFits : padding ≤ inputLength) :
    (∏ i ∈ cells, width i ^ symbol i).size ≤
      maxSymbol * (inputLength.log2 + 1)^2 + 1 := by sorry
