-- Prove2me | solution 1 for GlobalTheory.Forms.even_apply_self_of_add_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:02.876104+00:00
-- url     : https://prove2.me/submissions/2145293d-47fe-4798-b515-591816da835d

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_a4.hex_64.Thm_GlobalTheory_Forms_add_self_of_add_star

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
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]
namespace GlobalTheory.Forms
theorem _root_.solution {b : Bil Y ℤ} (hb : b ∈ balForms ℤ O Y ℤ) {w : O}
    (hw : w + star w = 1) (y : Y) : Even (b y y) :=
  ⟨_, (add_self_of_add_star hb hw y).symm⟩
end GlobalTheory.Forms
