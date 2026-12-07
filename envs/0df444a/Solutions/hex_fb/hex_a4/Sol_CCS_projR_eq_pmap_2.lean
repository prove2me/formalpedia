-- Prove2me | solution 2 for CCS.projR_eq_pmap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:34.406276+00:00
-- url     : https://prove2.me/submissions/cbcbb99f-91d4-4b0f-a270-750989087612

import Definitions.hex_ff.hex_ac.Def_EventStructures_General_Stable
import Definitions.hex_df.hex_b6.Def_EventStructures_Stable_Basic
import Definitions.hex_d5.hex_e0.Def_EventStructures_CCS_Syntax
import Definitions.hex_2b.hex_7d.Def_EventStructures_CCS_Par
set_option autoImplicit true
open GES
open CCS
variable {Name : Type*}
variable {E F : SES (Action Name)}
variable {c : Set (Tag E F)}
theorem solution (c : Set (Tag E F)) :
    projR c = GES.pmapSet (G := (parSES E F).toGES) (H := F.toGES) Tag.evR c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
