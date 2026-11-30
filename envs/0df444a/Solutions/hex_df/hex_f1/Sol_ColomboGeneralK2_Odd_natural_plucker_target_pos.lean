-- Prove2me | solution 1 for ColomboGeneralK2.Odd.natural_plucker_target_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:45.231165+00:00
-- url     : https://prove2.me/submissions/a89cf118-52b5-41d6-b2b8-e46dfd5e7fa9

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_3e.hex_0a.Thm_ColomboGeneralK2_OddPlucker_natural_plucker_frame


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat}
    (X : Matrix (Fin (n + 2)) (Fin (n + 3)) ℝ)
    (p : Fin (n + 3)) (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2))
    (hD : (X.submatrix (OddPlucker.middleEmb n)
      (OddPlucker.commonColEmb p)).det ≠ 0)
    (hden : 0 < OddPlucker.denMinor X)
    (hsmall : 0 < OddPlucker.smallJOneMinor X p hpLast)
    (hbig : 0 < OddPlucker.bigPJLastMinor X)
    (hcrossSmall : 0 ≤ OddPlucker.smallJLastMinor X p)
    (hcrossBig : 0 ≤ OddPlucker.bigJOnePMinor X) :
    0 < OddPlucker.targetMinor X p := by
  have hprod : 0 < OddPlucker.denMinor X * OddPlucker.targetMinor X p := by
    rw [OddPlucker.natural_plucker_frame X p hp0 hpLast hD]
    exact add_pos_of_pos_of_nonneg (mul_pos hsmall hbig)
      (mul_nonneg hcrossSmall hcrossBig)
  exact pos_of_mul_pos_right hprod hden.le
end ColomboGeneralK2.Odd
