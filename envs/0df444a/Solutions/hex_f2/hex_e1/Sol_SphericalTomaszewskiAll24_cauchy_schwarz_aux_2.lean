-- Prove2me | solution 2 for SphericalTomaszewskiAll24.cauchy_schwarz_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:38:09.875564+00:00
-- url     : https://prove2.me/submissions/f2251774-b85e-470d-9691-cb64722183c7

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_79.hex_d9.Thm_SphericalTomaszewskiAll24_cs_step
import Theorems.hex_c1.hex_a6.Thm_SphericalTomaszewskiAll24_dotInt_self_nonneg

open SphericalTomaszewskiAll24

theorem solution : ∀ (as bs : List Int), as.length = bs.length →
    dotInt as bs * dotInt as bs ≤ dotInt as as * dotInt bs bs
  | [], [], _ => Int.le_refl 0
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    exact cs_step a b (dotInt as as) (dotInt bs bs) (dotInt as bs)
      (dotInt_self_nonneg as) (dotInt_self_nonneg bs) (solution as bs hlen')
