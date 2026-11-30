-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.rowBound_of_printedML
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:25:16.980463+00:00
-- url     : https://prove2.me/submissions/2df2853d-1b6d-4430-a35d-b7c3af297a3e

import Definitions.hex_5b.hex_93.Def_AaronsonAmbainis_Bridge_Poly
import Definitions.hex_0b.hex_d3.Def_AaronsonAmbainis_Bridge_Transport
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
import Definitions.hex_00.hex_cb.Def_AaronsonAmbainis_Bridge_PrintedRow
import Theorems.hex_39.hex_98.Thm_AaronsonAmbainis_Bridge_rowBoundFin_of_restricted
import Theorems.hex_c9.hex_32.Thm_AaronsonAmbainis_Bridge_hasDegreeLE_iff_01
import Theorems.hex_9d.hex_48.Thm_AaronsonAmbainis_Bridge_rowBound_of_fin


set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution (h : FbsDegPrintedML) : RowBound :=
  rowBound_of_fin (rowBoundFin_of_restricted
    (fun n d hn hd f hf hdeg => h n d hn hd f hf (hasDegreeLE_iff_01.mp hdeg)))
end AaronsonAmbainis.Bridge
