-- Prove2me | solution 1 for UnconditionalPebbling.pebStep_total_dec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:59:08.802328+00:00
-- url     : https://prove2.me/submissions/f11e6c4e-7b66-4451-92c8-be15b26f9990

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_36.hex_ed.Thm_UnconditionalPebbling_natSum_update_sub2_add1

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n} {c c' : Config}
    (hs : PebStep G c c') : total n c' + 1 = total n c := by
  unfold total
  rw [natSum_congr (g := moveCfg c hs.u hs.v) hs.heq]
  have hne : hs.u ≠ hs.v := fun h => G.loopless hs.u (h ▸ hs.hadj)
  exact natSum_update_sub2_add1 hs.hu hs.hv hne c hs.hge
