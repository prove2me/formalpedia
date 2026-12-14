-- Prove2me | solution 1 for FourCubes.Minimum.monic_irreducible_map_rational_function_field
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:45:38.622481+00:00
-- url     : https://prove2.me/submissions/5cb139a5-24b3-4822-b00a-9e1caf694298

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Polynomial

/-- A monic branch polynomial retains its irreducibility after a purely
transcendental change of base. Specialization at zero proves the claim
over the polynomial ring, and Gauss's lemma passes to its fraction field. -/
theorem _root_.solution {K σ : Type*} [Field K]
    (P : K[X]) (hm : P.Monic) (hi : Irreducible P) :
    let A := MvPolynomial σ K
    let F := FractionRing A
    Irreducible (P.map (algebraMap K F)) ∧ (P.map (algebraMap K F)).natDegree = P.natDegree := by
  dsimp only
  let A := MvPolynomial σ K
  let F := FractionRing A
  letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  letI : IsIntegrallyClosed A := GCDMonoid.toIsIntegrallyClosed
  let c := algebraMap K A
  let e := MvPolynomial.eval (fun _ : σ => (0 : K))
  have he : e.comp c = RingHom.id K := by
    apply RingHom.ext
    intro k
    exact MvPolynomial.eval_C _
  have hs : (P.map c).map e = P := by rw [Polynomial.map_map, he, Polynomial.map_id]
  have hc : (P.map c).Monic := hm.map _
  have hp : Irreducible (P.map c) :=
    hc.irreducible_of_irreducible_map e (P.map c) (hs.symm ▸ hi)
  constructor
  · have hF := (hc.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hp
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A F] at hF
  · exact natDegree_map_eq_of_injective (algebraMap K F).injective P





end FourCubes.Minimum

end
