-- Prove2me | solution 1 for Erdos274.PrimeOrder.ordMod_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:10.511381+00:00
-- url     : https://prove2.me/submissions/dfa71fb8-57b9-4d98-b2c2-7ff92a154d39

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p q k : ℕ} (hk : 0 < k) (h1 : (q : ZMod p) ^ k = 1)
    (h2 : ∀ m, m < k → 0 < m → (q : ZMod p) ^ m ≠ 1) : ordMod p q = k :=
  (orderOf_eq_iff hk).mpr ⟨h1, h2⟩
end Erdos274.PrimeOrder
