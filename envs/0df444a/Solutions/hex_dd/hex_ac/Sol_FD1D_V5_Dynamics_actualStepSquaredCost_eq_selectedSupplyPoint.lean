-- Prove2me | solution 1 for FD1D.V5.Dynamics.actualStepSquaredCost_eq_selectedSupplyPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:46:27.838179+00:00
-- url     : https://prove2.me/submissions/6af93897-0c9a-43a1-8fcd-5831751e8f0a

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u : ℝ) :
    actualStepSquaredCost a C fallback u =
      (C.selectedSupplyPoint (stateDyadicMass a C.countState)
        fallback u - u) ^ 2 :=
  rfl
end FD1D.V5.Dynamics
