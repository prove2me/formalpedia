-- Prove2me | solution 1 for CVQKD.Invariant.fixed_vector_mem_pairCutoff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:33.951127+00:00
-- url     : https://prove2.me/submissions/ec374ce0-933f-4f11-b16c-d7da5ee45111

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_e1.hex_be.Thm_CVQKD_Invariant_finitePhotonCutoff_has_polynomial
import Theorems.hex_c9.hex_ec.Thm_CVQKD_Invariant_fixed_polynomial_generated
import Theorems.hex_21.hex_16.Thm_CVQKD_Invariant_polynomialVector_fixed_iff
import Theorems.hex_5a.hex_84.Thm_CVQKD_Resolution_pairSector_le_physicalDegree

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

private theorem sector_vector_projection (n q : ℕ) (x : PhysicalSpace n)
    (hx : x ∈ physicalPhotonSector n q) (P : ℕ → Prop) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => P d.degree) x =
      if P q then x else 0 := by
  apply lp.ext
  funext d
  rw [occupationProjection_apply]
  by_cases hd : d.degree = q
  · split_ifs <;> simp_all
  · have hz : x d = 0 := hx d hd
    split_ifs <;> simp_all

private theorem polynomialVector_pairEmbedding_expansion (n : ℕ) (q : MvPolynomial PairIndex ℂ) :
    polynomialVector (pairEmbedding n q) = ∑ d ∈ q.support,
      coeff d q • pairMonomial n (Finsupp.equivFunOnFinite d) := by
  conv_lhs => enter [2, 2]; rw [← support_sum_monomial_coeff q]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hm : monomial d (coeff d q) = coeff d q • monomial d (1 : ℂ) := by
    ext e
    simp [coeff_monomial, smul_eq_mul]
  rw [hm, map_smul, map_smul]
  congr 1
  have h := pairEmbedding_monomial n (Finsupp.equivFunOnFinite d)
  simpa only [Equiv.symm_apply_apply, pairMonomial] using congrArg polynomialVector h

private theorem pairMonomial_photon_projection (n : ℕ) (m : PairMultiplicity) (P : ℕ → Prop) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => P d.degree)
      (pairMonomial n m) = if P (2 * ∑ ij, m ij) then pairMonomial n m else 0 :=
  sector_vector_projection n (2 * ∑ ij, m ij) (pairMonomial n m)
    (pairSector_le_physicalDegree n _ (pairMonomial_mem_pairSector n _ m rfl)) P
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem solution (n : ℕ) (hn : 2 ≤ n) (K : ℕ) (x : PhysicalSpace n)
    (hfixed : ∀ U : ModeUnitary n, passiveAction n U x = x)
    (hcut : physicalPhotonCutoff n (2 * K) x = x) : x ∈ pairCutoff n K := by
  obtain ⟨p, hp⟩ := finitePhotonCutoff_has_polynomial n (2 * K) x hcut
  have hpfix := (polynomialVector_fixed_iff n p).mp
    (hp.symm ▸ (mem_fixedSpace n x).mpr hfixed)
  have hexp : x = ∑ d ∈ (pairRetraction n p).support,
      coeff d (pairRetraction n p) • pairMonomial n (Finsupp.equivFunOnFinite d) := by
    exact hp.symm.trans ((congrArg polynomialVector
      (fixed_polynomial_generated n hn p hpfix)).trans
      (polynomialVector_pairEmbedding_expansion n (pairRetraction n p)))
  rw [← hcut, hexp, map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_smul]
  change coeff d (pairRetraction n p) •
    occupationProjection (fun e : Occupation (PhysicalModes n) => e.degree ≤ 2 * K)
      (pairMonomial n (Finsupp.equivFunOnFinite d)) ∈ pairCutoff n K
  rw [pairMonomial_photon_projection n (Finsupp.equivFunOnFinite d) (fun q => q ≤ 2 * K)]
  split_ifs with hdegree
  · apply Submodule.smul_mem
    exact pairSector_le_pairCutoff n K _ (by omega)
      (pairMonomial_mem_pairSector n _ _ rfl)
  · simp
