-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.explicitBoundImproved_of_fbsDegreeBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T00:03:27.047807+00:00
-- url     : https://prove2.me/submissions/84ecb461-f9ea-4ab5-8502-01b204176133

import Definitions.hex_cf.hex_67.Def_AaronsonAmbainis_Chain
import Definitions.hex_00.hex_cb.Def_AaronsonAmbainis_Bridge_PrintedRow
import Definitions.hex_9b.hex_f3.Def_AaronsonAmbainis_Bridge_PrintedAA
import Definitions.hex_ac.hex_87.Def_AaronsonAmbainis_Conjecture
import Definitions.hex_a5.hex_8b.Def_AaronsonAmbainis_Bridge_Capstone
import Theorems.hex_86.hex_59.Thm_AaronsonAmbainis_Bridge_rowBound_of_printed
import Theorems.hex_98.hex_9b.Thm_AaronsonAmbainis_Bridge_rpow_five_halves
import Theorems.hex_e1.hex_b0.Thm_AaronsonAmbainis_Bridge_zo_sqrt_of_mainTheoremImproved
import Theorems.hex_bc.hex_90.Thm_AaronsonAmbainis_mainTheoremImproved_of_rowBound


set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution : FbsDegreeBound → ExplicitBoundImproved := by
  intro h N d p hp hrange ε hε hvar
  rw [rpow_five_halves hε.le]
  exact zo_sqrt_of_mainTheoremImproved
    (AaronsonAmbainis.mainTheoremImproved_of_rowBound (rowBound_of_printed h))
    N d p hp hrange ε hε hvar
end AaronsonAmbainis.Bridge
