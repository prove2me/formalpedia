-- Prove2me | solution 2 for Formalism.HC.CharData.toHostRaw_QS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:09.707249+00:00
-- url     : https://prove2.me/submissions/232ecfca-23bd-4bbb-a257-f3fec719e05b

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_5a.hex_87.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
open Formalism.HC.CharData
variable {φ : Frame} (D : CharData φ)
theorem solution : D.toHostRaw.QS = D.QS := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
