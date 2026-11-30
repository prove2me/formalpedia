-- Prove2me | solution 1 for HsVirial.signed_connected_ledger_eq_nbc_signed_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:19.927207+00:00
-- url     : https://prove2.me/submissions/d437ad11-51ef-4f96-8a92-9ebe49697403

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_6f.hex_42.Thm_HsVirial_signedList_eq_constant
import Theorems.hex_87.hex_fb.Thm_HsVirial_signed_connected_ledger_eq_nbc_tree_ledger

set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {A : Type}
    (P : NBCPairing A) :
    signedConnectedLedger P.all P.size =
      nbcSignedCount P.good P.rank := by
  rw [signed_connected_ledger_eq_nbc_tree_ledger P]
  exact signedList_eq_constant P.good P.size P.rank P.goodParity
end HsVirial
