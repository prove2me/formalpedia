-- Prove2me | solution 1 for ULHC.not_conn_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:09:17.947262+00:00
-- url     : https://prove2.me/submissions/4e52a4d6-ffb4-405c-ba7f-d17121758d51

import Definitions.hex_75.hex_97.Def_ULHC_Iso
import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Theorems.hex_92.hex_29.Thm_ULHC_Adj_symm
import Theorems.hex_a9.hex_3d.Thm_ULHC_Conn_symm
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans


set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {G : Finset Edge} {u v w : Pt} (huw : Conn G u w) (h : ¬ Conn G v u) :
    ¬ Conn G v w := fun h' => h (h'.trans huw.symm)
end ULHC
