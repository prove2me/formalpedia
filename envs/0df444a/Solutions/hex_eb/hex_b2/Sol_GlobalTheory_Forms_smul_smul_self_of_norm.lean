-- Prove2me | solution 1 for GlobalTheory.Forms.smul_smul_self_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:14.146464+00:00
-- url     : https://prove2.me/submissions/b341bc48-0e14-412a-ab84-ac2bbabb7c69

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_56.hex_bd.Thm_GlobalTheory_Forms_IsBalanced_smul_smul_of_norm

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
theorem _root_.solution {b : Bil Y A} (hb : b ∈ balForms S O Y A) {w : O} {n : ℤ}
    (hn : (n : O) = w * star w) (y : Y) : b (w • y) (w • y) = n • b y y :=
  hb.2.smul_smul_of_norm hn y y
end GlobalTheory.Forms
