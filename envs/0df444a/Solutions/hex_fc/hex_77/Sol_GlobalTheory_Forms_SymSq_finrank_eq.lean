-- Prove2me | solution 1 for GlobalTheory.Forms.SymSq.finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:51:31.401814+00:00
-- url     : https://prove2.me/submissions/dfa51dcb-6986-4854-b984-6af629fbe84f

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
namespace GlobalTheory.Forms.SymSq
theorem _root_.solution [Module.Finite ℤ Y] [Module.Free ℤ Y] :
    Module.finrank ℤ (SymSq Y) = (Module.finrank ℤ Y + 1).choose 2 := by
  classical
  rw [Module.finrank_eq_card_basis (basis (Module.Free.chooseBasis ℤ Y)), Sym2.card,
    Module.finrank_eq_card_chooseBasisIndex]
end GlobalTheory.Forms.SymSq
