-- Prove2me | solution 1 for P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:59:43.994059+00:00
-- url     : https://prove2.me/submissions/4d1750ba-b7a9-4a6b-aeaf-890be9fa1b03

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ModularLattice
theorem _root_.solution (A : FractionalIdeal (𝓞 E)⁰ E) {z w : E} (hz : z ∈ A) (hw : w ∈ A) : z + w ∈ A :=
  A.coeToSubmodule.add_mem hz hw
end GlobalTheory.ModularLattice
