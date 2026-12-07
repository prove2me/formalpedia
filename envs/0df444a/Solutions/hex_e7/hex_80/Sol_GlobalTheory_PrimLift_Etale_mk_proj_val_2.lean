-- Prove2me | solution 2 for GlobalTheory.PrimLift.Etale.mk_proj_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:28.572567+00:00
-- url     : https://prove2.me/submissions/5dbb6988-c037-4d62-9b78-47e953a85457

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
variable {X : Type} [TopologicalSpace X]
theorem solution {P : Set X → (X → ℂ) → Prop} (e : Etale P) :
    Etale.mk P (Etale.proj P e) e.val = e := by 
  rfl
