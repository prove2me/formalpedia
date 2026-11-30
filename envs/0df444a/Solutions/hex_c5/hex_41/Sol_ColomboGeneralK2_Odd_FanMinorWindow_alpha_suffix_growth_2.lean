-- Prove2me | solution 2 for ColomboGeneralK2.Odd.FanMinorWindow.alpha_suffix_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:07.358453+00:00
-- url     : https://prove2.me/submissions/9ad8531a-0df7-42b0-b0e1-63347631418e

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (t : Fin W.ell) :
    (D.alpha ⟨m - W.ell, by
      have := W.ell_le
      have ht := t.isLt
      omega⟩ : Nat) + (t : Nat) ≤
      (D.alpha ⟨m - W.ell + (t : Nat), by
        have := W.ell_le
        have := t.isLt
        omega⟩ : Nat) := by
  exact strictMono_fin_add_le D.alpha D.alpha_strictMono
    ⟨m - W.ell, by
      have := W.ell_le
      have hm := D.hm
      have ht := t.isLt
      omega⟩
    (t : Nat) (by
      change m - W.ell + (t : Nat) < m
      have := W.ell_le
      have := t.isLt
      omega)
end ColomboGeneralK2.Odd.FanMinorWindow
