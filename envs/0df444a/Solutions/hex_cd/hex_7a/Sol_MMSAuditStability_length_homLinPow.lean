-- Prove2me | solution 1 for MMSAuditStability.length_homLinPow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:28:32.521018+00:00
-- url     : https://prove2.me/submissions/128d7c18-b890-453c-83bc-352fc7265bb6

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_bd.hex_75.Thm_MMSAuditStability_length_homMulLin

open MMSAuditStability

theorem solution (A B : Int) (d : Nat) :
    (homLinPow A B d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ m ih => simp [homLinPow, length_homMulLin, ih]
