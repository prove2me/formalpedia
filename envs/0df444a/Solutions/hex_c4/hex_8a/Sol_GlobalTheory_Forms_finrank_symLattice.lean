-- Prove2me | solution 1 for GlobalTheory.Forms.finrank_symLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:31.015871+00:00
-- url     : https://prove2.me/submissions/69a4e48b-8f83-4c84-b541-ba4e8270db04

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq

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
namespace GlobalTheory.Forms
theorem _root_.solution [Module.Finite ℤ Y] [Module.Free ℤ Y] :
    Module.finrank ℤ (SymLattice Y) = (Module.finrank ℤ Y + 1).choose 2 := by
  rw [(SymSq.lift ℤ Y ℤ).finrank_eq, ← SymSq.finrank_eq]
  exact Module.finrank_linearMap_self ℤ ℤ _
end GlobalTheory.Forms
