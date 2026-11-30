-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.chi_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:29:49.106824+00:00
-- url     : https://prove2.me/submissions/e431356d-553d-47af-8fb3-f76f8ce8c876

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
variable (k : Type) [Field k]
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution : (chi k M).natDegree = Module.finrank k M :=
  LinearMap.charpoly_natDegree _
end PositivityTheory.Xgn.CharZeroFreeModule
