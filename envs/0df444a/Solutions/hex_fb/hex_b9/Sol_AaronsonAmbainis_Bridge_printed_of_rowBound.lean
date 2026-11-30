-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.printed_of_rowBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:53:55.705827+00:00
-- url     : https://prove2.me/submissions/631fa8d7-7dd0-4a44-b72d-58028051f0bf

import Definitions.hex_5b.hex_93.Def_AaronsonAmbainis_Bridge_Poly
import Definitions.hex_0b.hex_d3.Def_AaronsonAmbainis_Bridge_Transport
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
import Definitions.hex_00.hex_cb.Def_AaronsonAmbainis_Bridge_PrintedRow
import Theorems.hex_75.hex_5b.Thm_AaronsonAmbainis_Bridge_printedConcl_iff
import Theorems.hex_68.hex_16.Thm_AaronsonAmbainis_Bridge_hasDegreeLE_iff_poly_zo


set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution (h : RowBound) : FbsDegPrinted :=
  fun n d _ _ f hf hp =>
    (printedConcl_iff f d).mpr (h (Fin n) d f hf (hasDegreeLE_iff_poly_zo.mpr hp))
end AaronsonAmbainis.Bridge
