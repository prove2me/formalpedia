-- Prove2me | solution 1 for SLkWildCore.sl2_desnanot_mod_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:19:44.549257+00:00
-- url     : https://prove2.me/submissions/0e5440c2-9d62-4a68-acff-95cc66d94b3f

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT
import Theorems.hex_2a.hex_75.Thm_SLkWildCore_desnanot_jacobi_3x3

open SLkWildCore SLkWildCore.C8Config

theorem solution (m : Int) (a b c d e f g h i : Int)
    (hNW : det2 a b d e % m = 1 % m) (hNE : det2 b c e f % m = 1 % m)
    (hSW : det2 d e g h % m = 1 % m) (hSE : det2 e f h i % m = 1 % m) :
    (e * det3 a b c d e f g h i) % m = 0 := by
  rw [desnanot_jacobi_3x3]
  have hL : (det2 a b d e * det2 e f h i) % m = (1 * 1) % m := by
    rw [Int.mul_emod, hNW, hSE, ← Int.mul_emod]
  have hR : (det2 b c e f * det2 d e g h) % m = (1 * 1) % m := by
    rw [Int.mul_emod, hNE, hSW, ← Int.mul_emod]
  rw [Int.sub_emod, hL, hR]
  simp
