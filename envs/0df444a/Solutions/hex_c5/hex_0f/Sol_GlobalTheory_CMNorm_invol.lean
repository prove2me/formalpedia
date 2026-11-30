-- Prove2me | solution 1 for GlobalTheory.CMNorm.invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:57:18.265279+00:00
-- url     : https://prove2.me/submissions/bdcb3dae-45cf-486b-9112-8af6ea487f1e

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_CMNorm_span_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
namespace GlobalTheory.CMNorm
theorem _root_.solution (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) (c : Λ →+* Λ)
    (cR : R →ₐ[A] R) (hc : ∀ a, cR (ι a) = ι (c a)) (hcc : ∀ a, c (c a) = a) (r : R) :
    cR (cR r) = r := by
  refine span_ind ι hspan (p := fun r => cR (cR r) = r) (by simp) ?_ ?_ ?_ r
  · intro u v hu hv; simp [hu, hv]
  · intro a u hu; simp [hu]
  · intro a; simp [hc, hcc]
end GlobalTheory.CMNorm
