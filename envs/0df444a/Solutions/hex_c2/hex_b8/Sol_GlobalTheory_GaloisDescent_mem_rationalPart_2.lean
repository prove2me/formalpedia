-- Prove2me | solution 2 for GlobalTheory.GaloisDescent.mem_rationalPart
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:58.050492+00:00
-- url     : https://prove2.me/submissions/2c141b7e-77c5-4dbe-b6b8-3ec3fd0eb378

import Mathlib
import Definitions.hex_00.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsOneTmulOfForallFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open GlobalTheory GlobalTheory.GaloisDescent
variable {K L V G : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
theorem solution {W : Submodule L (L ⊗[K] V)} {v : V} :
    v ∈ rationalPart K W ↔ (1 : L) ⊗ₜ[K] v ∈ W := by 
  exact Iff.rfl
