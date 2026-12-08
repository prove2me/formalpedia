-- Prove2me | solution 3 for Formalism.HC.CharData.toHostRaw_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:20.490471+00:00
-- url     : https://prove2.me/submissions/965731f8-beb4-4632-b7c0-f4c6d1a10877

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
theorem solution : D.toHostRaw.d = D.d := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.toHostRaw.d; try unfold D.d; first | rfl | ring | abel | norm_num | simp_all | grind)
