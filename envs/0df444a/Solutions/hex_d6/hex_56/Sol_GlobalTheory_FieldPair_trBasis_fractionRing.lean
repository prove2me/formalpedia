-- Prove2me | solution 1 for GlobalTheory.FieldPair.trBasis_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:34.205026+00:00
-- url     : https://prove2.me/submissions/69674bb9-a5ff-4668-817e-2c440b39a367

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
namespace GlobalTheory.FieldPair
theorem _root_.solution (n : ℕ) :
    TrBasis (algebraMap k (FractionRing (MvPolynomial (Fin n) k)))
      fun i => algebraMap (MvPolynomial (Fin n) k) _ (MvPolynomial.X i) := by
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have h : IsTranscendenceBasis k
      (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) ∘
        MvPolynomial.X) := (IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp
  have e : (algebraMap k (FractionRing (MvPolynomial (Fin n) k))).toAlgebra =
      (inferInstance : Algebra k (FractionRing (MvPolynomial (Fin n) k))) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  unfold TrBasis
  rw [e]
  exact h
end GlobalTheory.FieldPair
