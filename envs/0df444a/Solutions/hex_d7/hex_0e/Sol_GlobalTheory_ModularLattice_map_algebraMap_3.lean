-- Prove2me | solution 3 for GlobalTheory.ModularLattice.map_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:34.022319+00:00
-- url     : https://prove2.me/submissions/3cf3d4a8-ddcb-45ff-bf9c-eb6d4c11db01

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
  | (try unfold algebraMap; try unfold conjO; first | rfl | ring | abel | norm_num | simp_all | grind)
