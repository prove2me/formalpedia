-- Prove2me | solution 1 for GroundTheory.Arith.Modular.scale_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:07:25.174186+00:00
-- url     : https://prove2.me/submissions/1afe139b-b142-48f5-b1a5-de6f5d024b7e

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Theorems.hex_6a.hex_f5.Thm_GroundTheory_Arith_Modular_scale_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DirectSum
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
variable {R : Type u} [CommRing R] {σ : Type*} {Q : Type*} [CommRing Q] (π : MvPolynomial σ R →+* Q)
  (i : σ)
namespace GroundTheory.Arith.Modular
theorem _root_.solution {m : ℕ} {a : MvPolynomial σ R} (ha : a.IsHomogeneous m) :
    scale π i a * algebraMap Q (Localization.Away (π (MvPolynomial.X i))) (π (MvPolynomial.X i) ^ m) =
      algebraMap Q _ (π a) := by
  conv_lhs => rw [a.as_sum]
  conv_rhs => rw [a.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hdeg : e.degree = m := by
    have := ha (MvPolynomial.mem_support_iff.mp he)
    rwa [Finsupp.degree_eq_weight_one]
  rw [← hdeg]
  exact scale_monomial π i e _
end GroundTheory.Arith.Modular
