-- Prove2me | solution 2 for PositivityTheory.LocInh.frob_map_mul_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:57.309119+00:00
-- url     : https://prove2.me/submissions/52049e11-42b9-4f1d-a471-e047a83ef57f

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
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
theorem solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (x : A) :
    f ((n : A) * x) = (n : B) * f x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
