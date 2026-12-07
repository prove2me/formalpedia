-- Prove2me | solution 2 for ChkDv.c2E
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:43.769124+00:00
-- url     : https://prove2.me/submissions/fcff3a94-7401-4228-a808-86ebe62ce9eb

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions
theorem solution : PI.Dv.projection_lemma_base_level ↔ Formalism.MainNotions.PrimeDegreeVariant.projection_lemma_base_level := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
