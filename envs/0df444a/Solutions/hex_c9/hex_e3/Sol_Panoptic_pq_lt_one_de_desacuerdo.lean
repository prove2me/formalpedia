-- Prove2me | solution 1 for Panoptic.pq_lt_one_de_desacuerdo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:09.740647+00:00
-- url     : https://prove2.me/submissions/88353645-033e-435b-b948-58e2aee95cdd

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Theorems.hex_68.hex_3d.Thm_Panoptic_techo_dos_anotadores

set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]
namespace Panoptic
theorem _root_.solution (sA sB : ℝ) (m a b tpA tpB : ℕ)
    (hab : a < b) (hA : tpA ≤ a) (hB : tpB ≤ m)
    (hsA : sA ≤ tpA) (hsB : sB ≤ tpB) (hm : 0 < m) :
    (sA + sB) / ((m : ℝ) + ((a : ℝ) + b) / 2) < 1 := by
  have hden : (0 : ℝ) < (m : ℝ) + ((a : ℝ) + b) / 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  rw [div_lt_one hden]
  have := techo_dos_anotadores m a b tpA tpB hab hA hB
  linarith
end Panoptic
