-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.locBasic_mem_locS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:14:57.571972+00:00
-- url     : https://prove2.me/submissions/d6398d38-91ed-43ce-9d94-b7f92b1663d1

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
theorem solution {S : Submonoid R} {L : Submodule R W} {x : W} :
    x ∈ locS S L ↔ ∃ s ∈ S, s • x ∈ L := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
