-- Prove2me | solution 3 for GlobalTheory.Forms.glAction_eq_pullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:12:20.773742+00:00
-- url     : https://prove2.me/submissions/aa9e12d7-90b4-4a21-a78a-d377787132ef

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
variable (S : Type*) [Semiring S] {Y Y' Y'' : Type*} [AddCommGroup Y] [AddCommGroup Y']
  [AddCommGroup Y''] (A : Type*) [AddCommGroup A] [Module S A]
variable {S A}
theorem solution (g : Y ≃ₗ[ℤ] Y) (b : Bil Y A) :
    glAction S Y A g b = pullback S A g.symm.toLinearMap b := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold glAction; try unfold pullback; try unfold g.symm.toLinearMap; first | rfl | omega | ring | norm_num | simp_all | grind)
