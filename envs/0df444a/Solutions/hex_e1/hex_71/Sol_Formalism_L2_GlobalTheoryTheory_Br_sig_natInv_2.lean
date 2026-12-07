-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.sig_natInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:01.297478+00:00
-- url     : https://prove2.me/submissions/6719eb32-0985-4963-bf7f-1b9af1a5b4ed

import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG Matrix
variable {E : Type} [Field E] [NumberField E]
theorem solution (σ : E →+* E) (T : ℕ) : σ ((T : E)⁻¹) = (T : E)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
