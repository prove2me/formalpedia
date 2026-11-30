-- Prove2me | solution 1 for Erdos274.PrimeOrder.tauOrd_seven_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:56.222861+00:00
-- url     : https://prove2.me/submissions/c5915c64-3324-4fd6-b165-2b9028af3942

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_60.hex_eb.Thm_Erdos274_PrimeOrder_lambdaBelow_seven
public import Theorems.hex_27.hex_26.Thm_Erdos274_PrimeOrder_sOrdSq_seven

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : tauOrd 7 ≤ sOrd 7 - 5 / 768 := by
  rw [tauOrd, lambdaBelow_seven, sOrdSq_seven]
  have h : (5 : ℚ) / 768 ≤ 5 / 12 * (1 / 64 + 1 / 531441 + 1 / 244140625) := by norm_num
  linarith
end Erdos274.PrimeOrder
