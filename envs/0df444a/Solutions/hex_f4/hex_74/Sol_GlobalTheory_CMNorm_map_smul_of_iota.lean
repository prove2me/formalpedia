-- Prove2me | solution 1 for GlobalTheory.CMNorm.map_smul_of_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:00:30.344925+00:00
-- url     : https://prove2.me/submissions/513fd6e2-fae5-46d2-b27c-b9a5278e869e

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
theorem _root_.solution (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤)
    {X Y : Type} [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module A Y] [Module R Y] [IsScalarTower A R Y]
    (F : X →ₗ[A] Y) (hF : ∀ a x, F (ι a • x) = ι a • F x) (r : R) (x : X) :
    F (r • x) = r • F x := by
  refine span_ind ι hspan (p := fun r => F (r • x) = r • F x) (by simp) ?_ ?_ (fun a => hF a x) r
  · intro u v hu hv; simp [add_smul, hu, hv]
  · intro a u hu; simp only [smul_assoc, map_smul, hu]
end GlobalTheory.CMNorm
