-- Prove2me | solution 1 for GlobalTheory.AugCot.map_bijective_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T11:59:06.017879+00:00
-- url     : https://prove2.me/submissions/1c2a3f94-487e-41bf-8cff-2404f3801322

import Mathlib
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory
open GlobalTheory.AugCot
variable {R A B C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] {εA : A →ₐ[R] R} {εB : B →ₐ[R] R} {εC : C →ₐ[R] R}
namespace GlobalTheory.AugCot
theorem _root_.solution (φ : A →ₐ[R] B) (h : εB.comp φ = εA)
    (hφ : (φ : A →+* B).Etale) : Function.Bijective (map φ h) := by
  letI : Algebra A B := (φ : A →+* B).toAlgebra
  haveI : Algebra.Etale A B := hφ
  exact map_bijective_of_formallyEtale φ h (inferInstanceAs (Algebra.FormallyEtale A B))
end GlobalTheory.AugCot
