-- Prove2me | solution 2 for GlobalTheory.PrimaryTorsionBlocks.mem_annOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:25.918371+00:00
-- url     : https://prove2.me/submissions/4db7163a-60a4-4b1d-9941-2ebbf16ab28d

import Mathlib
import Definitions.hex_fd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCountMultiplicativePrimePowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PrimaryTorsionBlocks
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
theorem solution {x : M} {a : R} : a ∈ annOf x ↔ a • x = 0 := by 
  exact Iff.rfl
