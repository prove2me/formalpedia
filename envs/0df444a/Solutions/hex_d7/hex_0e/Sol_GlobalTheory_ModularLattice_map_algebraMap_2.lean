-- Prove2me | solution 2 for GlobalTheory.ModularLattice.map_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:13.162004+00:00
-- url     : https://prove2.me/submissions/9de9b9d8-6cdb-4866-8ba2-c81dbdb07021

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
theorem solution (σ : E →+* E) (o : 𝓞 E) :
    σ (algebraMap (𝓞 E) E o) = algebraMap (𝓞 E) E (conjO σ o) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
