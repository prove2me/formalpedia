-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.segChain_deg_even
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:11.998263+00:00
-- url     : https://prove2.me/submissions/de8a94e0-b250-406a-927a-6922e1fee8b9

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg

set_option autoImplicit false
open Formalism.MainNotions.G

theorem solution {s p r : ℕ} (S : SegData s) (aTop : Fin s → ℕ)
    (b : SegBlock s r) (x : Fin (2 * s + 1)) (u : Fin s)
    (hx : (x : ℕ) = 2 * (u : ℕ)) (hu : S.sigma ≤ (u : ℕ)) :
    (segChain p S aTop b).deg x = b.o u := by
  have hu' := u.isLt
  have hne : (x : ℕ) ≠ 2 * s := by omega
  have ht : topOf x hne = u := Fin.ext (by simp [topOf]; omega)
  simp only [segChain]
  rw [dif_neg hne, if_pos (by omega), ht, if_neg (by omega)]

