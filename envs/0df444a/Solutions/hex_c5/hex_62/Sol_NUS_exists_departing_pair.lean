-- Prove2me | solution 1 for NUS.exists_departing_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:36:53.735047+00:00
-- url     : https://prove2.me/submissions/500ed46e-2b5b-44ed-8d0a-d51d8a98112b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_a8.hex_82.Thm_NUS_MinimalNUS_clean_rectangle


set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {p n : ℕ} [Fact p.Prime] (S : MinimalNUS p n)
    (P : S.Pairing) (X Y : Finset (Fin n)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y) (hlight : 2 ^ (X.card + Y.card - 2) < p) :
    ∃ t ∈ MinimalNUS.rectangle X Y, P.μ t ∉ MinimalNUS.rectangle X Y := by
  by_contra h
  push Not at h
  have hinv : ∀ t ∈ MinimalNUS.rectangle X Y,
      P.μ t ∈ MinimalNUS.rectangle X Y := by
    intro t ht
    exact h t ht
  have hp := MinimalNUS.clean_rectangle S P X Y hX hY hXY hinv
  omega
end NUS
