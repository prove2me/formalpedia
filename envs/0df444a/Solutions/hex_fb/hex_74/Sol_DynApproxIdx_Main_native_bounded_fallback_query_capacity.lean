-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:41:52.677396+00:00
-- url     : https://prove2.me/submissions/982e2b16-5703-4afc-adec-b3a695c35279

import Definitions.hex_09.hex_a3.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryCapacity
import Theorems.hex_dc.hex_17.Thm_DynApproxIdx_Main_native_fallback_fits

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackFits (fallbackWidth)
open DynApproxIdx.Main.RangeTree.RAM (cap)

theorem solution : NativeBoundedFallbackQueryCapacity.Spec := by
  intro k s σ w d hk restricted width wide i o hσ κ P ho
  subst o
  have fits := native_fallback_fits k s σ w d hk restricted width wide i (.qry κ P) hσ
  have len := (fits.query κ P rfl).1
  have sLower : 2 ≤ s := by
    obtain ⟨_, pow, _, _⟩ := restricted
    have two : 2 ≤ 2^k := by
      calc 2=2^1 := by norm_num
        _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have mLe : maxLen k σ+maxWord σ+1 ≤ s+maxLen k σ+maxWord σ := by omega
  have capLe : s+maxLen k σ+maxWord σ < cap (s+maxLen k σ+maxWord σ) := by
    unfold cap
    have powLe : s+maxLen k σ+maxWord σ+3 ≤
        (s+maxLen k σ+maxWord σ+3)^8 :=
      Nat.le_self_pow (by decide : 8 ≠ 0) (s+maxLen k σ+maxWord σ+3)
    omega
  exact lt_of_lt_of_le len (lt_of_le_of_lt mLe capLe).le
