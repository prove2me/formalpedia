-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameFactors.of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:16:20.316236+00:00
-- url     : https://prove2.me/submissions/e81da3fb-2b64-497d-b36e-5a8c0b5a1943

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {R : Type} [Ring R]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
namespace GlobalTheory.AdmLoc
namespace SameFactors
theorem _root_.solution {f : A →ₗ[R] M} {g : M →ₗ[R] C} (hf : Function.Injective f)
    (hg : Function.Surjective g) (H : Function.Exact f g) (h : IsFiniteLength R M) :
    SameFactors R M (A × C) :=
  SameFactors.of_exact_of_exact hf hg H LinearMap.inl_injective LinearMap.snd_surjective .inl_snd
    (SameFactors.refl (h.of_injective hf)) (SameFactors.refl (h.of_surjective hg))
end SameFactors
end GlobalTheory.AdmLoc
