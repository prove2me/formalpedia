-- Prove2me | solution 2 for GlobalTheory.Forms.SymSq.dualEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:42.785583+00:00
-- url     : https://prove2.me/submissions/3bd40905-a51f-4041-9e40-f661a50284f1

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (Y : Type*) [AddCommGroup Y]
open GlobalTheory.Forms.SymSq
variable {Y}
variable {A : Type*} [AddCommGroup A] [Module S A]
theorem solution [Module.Finite ℤ Y] [Module.Free ℤ Y] (y y' : Y) (b : SymLattice Y) :
    dualEquiv Y (mk y y') b = (b : Bil Y ℤ) y y' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
