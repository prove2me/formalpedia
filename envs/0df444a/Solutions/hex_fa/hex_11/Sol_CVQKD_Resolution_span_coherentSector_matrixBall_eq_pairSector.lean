-- Prove2me | solution 1 for CVQKD.Resolution.span_coherentSector_matrixBall_eq_pairSector
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:36.001628+00:00
-- url     : https://prove2.me/submissions/a214230f-ef78-4ecd-96bc-7a93e115cd14

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder CVQKD.Resolution
open MvPolynomial
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem coherentSector_expansion (n k : ℕ) (A : ParameterMatrix) :
    coherentSector n k A = ∑ m ∈ Finset.piAntidiag Finset.univ k,
      ((k.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ) *
        ∏ ij : Fin 2 × Fin 2, A ij.1 ij.2 ^ m ij) • pairMonomial n m := by
  classical
  rw [coherentSector, coupling_copyMatrix]
  have hsum : (∑ i, ∑ j, A i j • pairPolynomial n i j) =
      ∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 • pairPolynomial n ij.1 ij.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hsum, Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [smul_pow, Finset.prod_smul, ← C_eq_coe_nat, ← smul_eq_C_mul,
    map_smul, smul_smul, pairMonomial, mul_assoc]

private theorem sectorAmplitudePolynomial_eval (n k : ℕ) (u : PhysicalSpace n) (A : ParameterMatrix) :
    eval (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2) (sectorAmplitudePolynomial n k u) =
      inner ℂ u (coherentSector n k A) := by
  classical
  rw [sectorAmplitudePolynomial, map_sum, coherentSector_expansion, inner_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), inner_smul_right]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  ring

private theorem sectorAmplitudePolynomial_coeff (n k : ℕ) (u : PhysicalSpace n)
    (m : PairMultiplicity) (hm : ∑ ij, m ij = k) :
    coeff (Finsupp.equivFunOnFinite.symm m) (sectorAmplitudePolynomial n k u) =
      (k.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ) *
        inner ℂ u (pairMonomial n m) := by
  classical
  rw [sectorAmplitudePolynomial, coeff_sum]
  rw [Finset.sum_eq_single m]
  · simp
  · intro l _ hl
    rw [coeff_monomial, if_neg]
    exact fun h => hl (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h
    have hm' : m ∈ Finset.piAntidiag Finset.univ k := by
      simpa only [Finset.mem_piAntidiag, Finset.mem_univ, not_true_eq_false,
        false_implies, implies_true, and_true] using hm
    exact (h hm').elim

private theorem exists_smul_mem_matrixBall (A : ParameterMatrix) :
    ∃ z : ℂ, z ≠ 0 ∧ z • A ∈ matrixBall := by
  have h0 : (0 : ParameterMatrix) ∈ matrixBall := by
    change (1 - (0 : ParameterMatrix) * (0 : ParameterMatrix).conjTranspose).PosDef
    simpa using (Matrix.PosDef.one : (1 : ParameterMatrix).PosDef)
  have hc : Continuous (fun z : ℂ => z • A) := continuous_id.smul continuous_const
  have hopen : IsOpen {z : ℂ | z • A ∈ matrixBall} := isOpen_matrixBall.preimage hc
  have hz0 : (0 : ℂ) ∈ {z : ℂ | z • A ∈ matrixBall} := by simpa using h0
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hopen 0 hz0
  refine ⟨((ε / 2 : ℝ) : ℂ), ?_, he ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (by positivity)
  · simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)] using (half_lt_self hε)

private theorem inner_coherentSector_eq_zero_all_of_matrixBall (n k : ℕ) (u : PhysicalSpace n)
    (hu : ∀ A ∈ matrixBall, inner ℂ u (coherentSector n k A) = 0) :
    ∀ A : ParameterMatrix, inner ℂ u (coherentSector n k A) = 0 := by
  intro A
  obtain ⟨z, hz, hA⟩ := exists_smul_mem_matrixBall A
  have h := hu (z • A) hA
  rw [coherentSector_phase, inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)

private theorem inner_pairMonomial_eq_zero_of_coherent (n k : ℕ) (u : PhysicalSpace n)
    (hu : ∀ A ∈ matrixBall, inner ℂ u (coherentSector n k A) = 0)
    (m : PairMultiplicity) (hm : ∑ ij, m ij = k) : inner ℂ u (pairMonomial n m) = 0 := by
  have hall := inner_coherentSector_eq_zero_all_of_matrixBall n k u hu
  have hp : sectorAmplitudePolynomial n k u = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact (sectorAmplitudePolynomial_eval n k u (fun i j => x (i,j))).trans (hall _)
  have hc := sectorAmplitudePolynomial_coeff n k u m hm
  rw [hp, coeff_zero] at hc
  have hf : (k.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ) ≠ 0 := by
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k))
      (by exact_mod_cast (Nat.multinomial_pos Finset.univ m).ne')
  exact (mul_eq_zero.mp hc.symm).resolve_left hf
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n k : ℕ) :
    Submodule.span ℂ {v : PhysicalSpace n | ∃ A ∈ matrixBall, v = coherentSector n k A} =
      pairSector n k := by
  let S : Submodule ℂ (PhysicalSpace n) :=
    Submodule.span ℂ {v : PhysicalSpace n | ∃ A ∈ matrixBall, v = coherentSector n k A}
  have hle : S ≤ pairSector n k := by
    apply Submodule.span_le.mpr
    rintro v ⟨A, _, rfl⟩
    exact coherentSector_mem_pairSector n k A
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hle
  apply le_antisymm hle
  apply (Submodule.orthogonal_le_orthogonal_iff).mp
  intro u hu
  have hcoh : ∀ A ∈ matrixBall, inner ℂ u (coherentSector n k A) = 0 := by
    intro A hA
    exact inner_eq_zero_symm.mp (hu _ (Submodule.subset_span ⟨A, hA, rfl⟩))
  rw [Submodule.mem_orthogonal']
  apply Submodule.span_induction
  · rintro v ⟨m, hm, rfl⟩
    exact inner_pairMonomial_eq_zero_of_coherent n k u hcoh m hm
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_right, hx, mul_zero]
