-- Prove2me | solution 1 for Poly1305BoringsslV2.subroutineOk_init_update_finish
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:40:01.038519+00:00
-- url     : https://prove2.me/submissions/b7ec222d-9c2f-4489-b3d2-ef965c2e81a2

import Theorems.hex_e7.hex_c6.Thm_Poly1305BoringsslV2_initOk_rep
import Theorems.hex_3e.hex_b5.Thm_Poly1305BoringsslV2_updateOk_rep
import Theorems.hex_d9.hex_1c.Thm_Poly1305BoringsslV2_finishOk_rep

theorem solution :
    ∃ Rep : Poly1305Boringssl.StateRep,
      Poly1305BoringsslV2.initOk Rep ∧ Poly1305BoringsslV2.updateOk Rep ∧ Poly1305BoringsslV2.finishOk Rep :=
  ⟨Poly1305BoringsslV2.Rep, Poly1305BoringsslV2.initOk_rep, Poly1305BoringsslV2.updateOk_rep,
    Poly1305BoringsslV2.finishOk_rep⟩
