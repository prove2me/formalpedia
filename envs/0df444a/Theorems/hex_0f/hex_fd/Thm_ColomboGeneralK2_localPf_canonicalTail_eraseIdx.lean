-- Prove2me | Theorems.hex_0f.hex_fd.Thm_ColomboGeneralK2_localPf_canonicalTail_eraseIdx
-- name    : ColomboGeneralK2.localPf_canonicalTail_eraseIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:15.034754+00:00
-- url     : https://prove2.me/theorems/0ffded20-f03e-517f-9b05-d29505eba184
-- title:
--   Colombo General K2: local Pf canonical Tail erase Idx
-- statement:
--   The erased canonical list is `localPf` of the canonical two-row
--   submatrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L134-L153
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L134-L153

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]

theorem ColomboGeneralK2.localPf_canonicalTail_eraseIdx {n : Nat}
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R)
    (k : Fin (2 * n + 1)) :
    localPf A
        ((List.ofFn (fun row : Fin (2 * n + 1) ↦
          (Fin.succ row : Fin (2 * (n + 1))))).eraseIdx k) =
      localPf
        (A.submatrix (fun row ↦ Fin.succ (k.succAbove row))
          (fun col ↦ Fin.succ (k.succAbove col)))
        (List.ofFn id) := by sorry
