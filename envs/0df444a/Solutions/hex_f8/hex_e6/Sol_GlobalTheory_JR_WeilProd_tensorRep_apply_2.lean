-- Prove2me | solution 2 for GlobalTheory.JR.WeilProd.tensorRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:10:14.583943+00:00
-- url     : https://prove2.me/submissions/52063f56-b2ad-4885-8d23-775bc6d1f35e

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.WeilProd
theorem solution {G H X Y : Type} (W₁ : G → (X → ℂ) → X → ℂ) (W₂ : H → (Y → ℂ) → Y → ℂ) (g : G × H)
    (f : X × Y → ℂ) (p : X × Y) :
    tensorRep W₁ W₂ g f p = W₁ g.1 (fun u => W₂ g.2 (fun v => f (u, v)) p.2) p.1 := by 
  rfl
