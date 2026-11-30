-- Prove2me | solution 1 for GlobalTheory.GaussLocal.equivOfIsLocalization_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:11.90868+00:00
-- url     : https://prove2.me/submissions/55c9a295-637d-486e-ad75-c211137c26cf

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_AlgebraMapBaseMemMaximalIdealIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial IsLocalRing
noncomputable section
open GlobalTheory
open GlobalTheory.GaussLocal
variable {O : Type*} [CommRing O] (p : Ideal O) [p.IsPrime] (σ : Type*)
variable {p σ}
variable (p σ)
variable {p} {O₂ : Type*} [CommRing O₂] {q : Ideal O₂} [q.IsPrime]
variable (p) (A : Type*) [CommRing A] [Algebra O A] [IsLocalRing A] [IsLocalization.AtPrime A p]
namespace GlobalTheory.GaussLocal
theorem _root_.solution (f : MvPolynomial σ O) :
    equivOfIsLocalization p σ A (algebraMap _ _ f) =
      algebraMap _ _ (MvPolynomial.map (algebraMap O A) f) := by
  rw [equivOfIsLocalization, AlgEquiv.ofBijective_apply, ← AlgHom.coe_toRingHom,
    mapLocalization_toRingHom, map_algebraMap]
end GlobalTheory.GaussLocal
