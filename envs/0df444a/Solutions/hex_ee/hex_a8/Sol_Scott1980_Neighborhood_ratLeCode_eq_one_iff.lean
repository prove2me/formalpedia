-- Prove2me | solution 1 for Scott1980.Neighborhood.ratLeCode_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:15.123895+00:00
-- url     : https://prove2.me/submissions/72f29926-db19-4297-92c0-807fed902a6f

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_4e.hex_7c.Thm_Scott1980_Neighborhood_qDen_pos
import Theorems.hex_d5.hex_02.Thm_Scott1980_Neighborhood_decodeRat_eq
import Theorems.hex_93.hex_06.Thm_Domain_Recursive_isZero_eq_one_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c1 c2 : ℕ) :
    ratLeCode (Nat.pair c1 c2) = 1 ↔ decodeRat c1 ≤ decodeRat c2 := by
  unfold ratLeCode
  rw [unpair_pair_fst, unpair_pair_snd, isZero_eq_one_iff, Nat.sub_eq_zero_iff_le]
  rw [decodeRat_eq c1, decodeRat_eq c2, Rat.mkRat_eq_div, Rat.mkRat_eq_div,
    div_le_div_iff₀ (by exact_mod_cast qDen_pos c1) (by exact_mod_cast qDen_pos c2),
    ← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> nlinarith [h]
end Scott1980.Neighborhood
