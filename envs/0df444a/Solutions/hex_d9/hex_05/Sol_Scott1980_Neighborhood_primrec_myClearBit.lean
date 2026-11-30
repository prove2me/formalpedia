-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_myClearBit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:18:10.445458+00:00
-- url     : https://prove2.me/submissions/acbc5de0-8416-4ca4-872f-c55fca261d05

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_ac.hex_1c.Thm_Domain_Recursive_primrec_two_pow
import Theorems.hex_62.hex_f9.Thm_P2M_Domain_Recursive_primrec_sub__65ab16ca9c2d


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec (fun t => myClearBit t.unpair.1 t.unpair.2) := by
  have hpow : Nat.Primrec (fun t : ℕ => (2 : ℕ) ^ t.unpair.2) := primrec_two_pow Nat.Primrec.right
  exact (primrec_sub₂ Nat.Primrec.left hpow).of_eq fun _ => rfl
end Scott1980.Neighborhood
