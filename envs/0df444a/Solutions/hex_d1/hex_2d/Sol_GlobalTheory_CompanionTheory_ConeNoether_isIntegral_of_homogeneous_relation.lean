-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeNoether.isIntegral_of_homogeneous_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:59:25.862634+00:00
-- url     : https://prove2.me/submissions/779c5574-d2ec-4d4b-ac1d-6221195e2c21

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_CompanionTheory_ConeNoether_prod_pow_lead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether
namespace GlobalTheory.CompanionTheory.ConeNoether
theorem _root_.solution {K R S ι : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [Fintype ι]
    (F : MvPolynomial ι K) {n : ℕ} (hF : F.IsHomogeneous n) (a : ι → K) (ha : eval a F ≠ 0)
    (v : ι → R) (u : S)
    (h0 : aeval (fun i => algebraMap R S (v i) + algebraMap K S (a i) * u) F = 0) :
    IsIntegral R u := by
  classical
  let g : ι → Polynomial R := fun i =>
    Polynomial.C (v i) + Polynomial.C (algebraMap K R (a i)) * Polynomial.X
  have hgd : ∀ i, (g i).natDegree ≤ 1 := fun i => by
    simpa [g, add_comm] using
      Polynomial.natDegree_linear_le (a := algebraMap K R (a i)) (b := v i)
  have hgc : ∀ i, (g i).coeff 1 = algebraMap K R (a i) := fun i => by
    simp [g, Polynomial.coeff_C]
  have hdeg : ∀ d ∈ F.support, ∑ i, d i = n := fun d hd => by
    have := hF (mem_support_iff.1 hd)
    simpa [Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum_fintype] using this
  let p : Polynomial R := aeval g F
  have hp : p = ∑ d ∈ F.support,
      Polynomial.C (algebraMap K R (coeff d F)) * ∏ i, g i ^ d i := by
    simp only [p, aeval_def, eval₂_eq']
    rfl
  have hpd : p.natDegree ≤ n := by
    rw [hp]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have := (prod_pow_lead Finset.univ d g _ hgd hgc).1
    rwa [hdeg d hd] at this
  have hpc : p.coeff n = algebraMap K R (eval a F) := by
    rw [hp, eval_eq', map_sum, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := (prod_pow_lead Finset.univ d g _ hgd hgc).2
    rw [hdeg d hd] at this
    rw [Polynomial.coeff_C_mul, this]
    simp
  have hpe : Polynomial.eval₂ (algebraMap R S) u p = 0 := by
    have h1 := comp_aeval_apply (R := K) (f := g)
      ((Polynomial.aeval (R := R) u).restrictScalars K) F
    have h2 : (fun i => ((Polynomial.aeval (R := R) u).restrictScalars K) (g i)) =
        fun i => algebraMap R S (v i) + algebraMap K S (a i) * u := by
      funext i
      simp [g, IsScalarTower.algebraMap_apply K R S]
    rw [h2, h0] at h1
    simpa [Polynomial.aeval_def, p] using h1
  let b : R := algebraMap K R (eval a F)⁻¹
  have hb : b * algebraMap K R (eval a F) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  refine ⟨Polynomial.C b * p, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
      ((Polynomial.natDegree_C_mul_le _ _).trans hpd) ?_
    rw [Polynomial.coeff_C_mul, hpc, hb]
  · rw [Polynomial.eval₂_mul, hpe, mul_zero]
end GlobalTheory.CompanionTheory.ConeNoether
