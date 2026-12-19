-- Prove2me | solution 1 for CVQKD.Invariant.finitePhotonCutoff_has_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:40.490968+00:00
-- url     : https://prove2.me/submissions/61a89e8b-15f2-4758-ac5c-1621a788cb53

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem polynomialVector_photonCutoffPolynomial (n Q : ℕ) (x : PhysicalSpace n) :
    polynomialVector (photonCutoffPolynomial n Q x) = physicalPhotonCutoff n Q x := by
  classical
  apply lp.ext
  funext d
  simp only [polynomialVector_apply, photonCutoffPolynomial, coeff_sum, coeff_monomial,
    physicalPhotonCutoff, occupationProjection_apply]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne')
  · simp
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution (n Q : ℕ) (x : PhysicalSpace n)
    (hx : physicalPhotonCutoff n Q x = x) :
    ∃ p : MvPolynomial (PhysicalModes n) ℂ, polynomialVector p = x :=
  ⟨photonCutoffPolynomial n Q x, (polynomialVector_photonCutoffPolynomial n Q x).trans hx⟩
