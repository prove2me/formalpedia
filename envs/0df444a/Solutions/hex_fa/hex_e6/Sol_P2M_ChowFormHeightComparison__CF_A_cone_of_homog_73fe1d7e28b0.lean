-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:51:52.714798+00:00
-- url     : https://prove2.me/submissions/1d949a96-e3e5-4b22-9e1d-3019f9755053

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution {d : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) :
    cone c t g = Polynomial.X ^ d * Polynomial.C (eval₂Hom c t g) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  simp only [cone, map_sum, eval₂Hom_monomial, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have : a.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.1 ha)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod, map_pow]
  rw [← this, Finsupp.degree_apply, mul_left_comm, RingHom.comp_apply]
end ChowFormHeightComparison₂.CF.A
