-- Prove2me | solution 1 for O3.secantScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:27.850335+00:00
-- url     : https://prove2.me/submissions/2eb1bba9-9886-4f54-a9a6-49dd82b24d0f

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p q : ℝ}
    {grad : Point d → Point d} {x₀ z₀ : Point d}
    (hx : z₀ ≠ x₀) (hg : grad z₀ ≠ grad x₀) :
    0 < secantScale p q grad x₀ z₀ := by
  have hxsub : z₀ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hgsub : grad z₀ - grad x₀ ≠ 0 := sub_ne_zero.mpr hg
  exact div_pos (lpNorm_pos_of_ne_zero hgsub) (lpNorm_pos_of_ne_zero hxsub)
end O3
