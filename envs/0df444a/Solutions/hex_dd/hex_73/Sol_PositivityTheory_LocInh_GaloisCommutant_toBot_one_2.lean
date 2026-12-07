-- Prove2me | solution 2 for PositivityTheory.LocInh.GaloisCommutant.toBot_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:57.500517+00:00
-- url     : https://prove2.me/submissions/96e70c98-4440-4cf1-8035-e607f1cdbc34

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
theorem solution : Per6.toBot (1 : GQ l) = 1 := by 
  first | rfl | exact map_one _
