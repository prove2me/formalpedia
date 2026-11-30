-- Prove2me | solution 1 for LateralTheory.E.E4.LeafOrdInfHom_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:50.152086+00:00
-- url     : https://prove2.me/submissions/d020ed0d-1a25-4c19-b77e-362661060f9f

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Theorems.hex_ed.hex_b1.Thm_LateralTheory_E_E4_LeafOrdInfHom_of
import Theorems.hex_90.hex_4e.Thm_LateralTheory_E_E4_integral_over_inverse_transcendental_of_local_at_infinity_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution (hO : LeafOrdInfLocal) : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B] (g : Polynomial k →ₐ[k] B), Function.Injective g → g.Finite →
  ∃ (n : ℕ) (φ : Bˣ →* Multiplicative (Fin n → ℤ)), ∀ u : Bˣ, φ u = 1 →
    IsIntegral (Algebra.adjoin k {(algebraMap B (FractionRing B) (g Polynomial.X))⁻¹})
      (algebraMap B (FractionRing B) (u : B)) :=
  LeafOrdInfHom_of hO integral_over_inverse_transcendental_of_local_at_infinity_holds
end LateralTheory.E.E4
