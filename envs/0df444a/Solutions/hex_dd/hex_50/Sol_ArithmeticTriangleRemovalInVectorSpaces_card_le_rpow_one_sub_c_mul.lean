-- Prove2me | solution 1 for ArithmeticTriangleRemovalInVectorSpaces.card_le_rpow_one_sub_c_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:17:55.640813+00:00
-- url     : https://prove2.me/submissions/ff8efad9-2cc8-4e82-932a-3d905c1fd74b

module
public import Definitions.hex_79.hex_10.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_MulticoloredSumFree_Exponent
public import Definitions.hex_f4.hex_8f.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_Construction_LowerBound
public import Definitions.hex_0b.hex_29.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_DisjointTriangles_MaximalFamily
public import Definitions.hex_1b.hex_71.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_DisjointTriangles_TensorPower
public import Definitions.hex_22.hex_b8.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_MulticoloredSumFree_Product
public import Definitions.hex_07.hex_10.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_MulticoloredSumFree_TensorPower
public import Definitions.hex_b8.hex_53.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_Tightness_Exponent
public import Definitions.hex_af.hex_16.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_ZMod
public import Theorems.hex_92.hex_92.Thm_ArithmeticTriangleRemovalInVectorSpaces_IsMulticoloredSumFree_card_le_card_rpow


set_option autoImplicit true
@[expose] public section
public section
open Finset Function
open ArithmeticTriangleRemovalInVectorSpaces
variable {p n : ℕ} [Fact p.Prime]
namespace ArithmeticTriangleRemovalInVectorSpaces
theorem _root_.solution {ι : Type*} [Fintype ι] {x y z : ι → Fin n → ZMod p}
    (h : ∀ i j k, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    Fintype.card ι ≤ (p : ℝ) ^ ((1 - c p) * n) := by
  have := IsMulticoloredSumFree.card_le_card_rpow (p := p) h
  rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm] at this
end ArithmeticTriangleRemovalInVectorSpaces
