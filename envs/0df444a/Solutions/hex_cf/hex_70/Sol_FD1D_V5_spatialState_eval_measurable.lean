-- Prove2me | solution 1 for FD1D.V5.spatialState_eval_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:28:38.485049+00:00
-- url     : https://prove2.me/submissions/8ca96091-a550-4ab6-848d-9cc452affb8b

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution (j : Fin m) :
    Measurable (fun s : SpatialState m => s j) :=
  measurable_pi_apply j
end FD1D.V5
