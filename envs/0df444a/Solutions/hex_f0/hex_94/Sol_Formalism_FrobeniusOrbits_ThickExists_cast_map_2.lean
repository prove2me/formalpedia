-- Prove2me | solution 2 for Formalism.FrobeniusOrbits.ThickExists.cast_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:51.84456+00:00
-- url     : https://prove2.me/submissions/ccb02c0d-1f88-421b-bd83-b07225c27029

import Mathlib
import Definitions.hex_b3.hex_f6.Def_Formalism_FrobeniusOrbits_HostThickExists
import Definitions.hex_03.hex_d7.Def_Lemmata_GeneralBFactSecondLast_Imports
import Definitions.hex_4e.hex_40.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ThickExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FrobeniusOrbits Formalism.FrobeniusOrbits.ThickExists
theorem solution (B : ℕ) {S : ℕ} (v : Fin S → ℕ) :
    ((Behrend.map B v : ℕ) : ℤ) = ∑ m, (v m : ℤ) * (B : ℤ) ^ (m : ℕ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
