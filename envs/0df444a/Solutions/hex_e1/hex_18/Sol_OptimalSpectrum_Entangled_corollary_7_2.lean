-- Prove2me | solution 1 for OptimalSpectrum.Entangled.corollary_7_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:40:51.424673+00:00
-- url     : https://prove2.me/submissions/7c4d472a-c47a-4ece-9d9b-628e7ba8ea43
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_42.hex_5f.Def_QAlgorithms_Defs_GeneralPOVMs
import Definitions.hex_0f.hex_85.Def_OptimalSpectrum_Entangled_phiPoly
import Definitions.hex_3a.hex_fe.Def_OptimalSpectrum_Entangled_psiPoly
import Definitions.hex_d0.hex_f2.Def_OptimalSpectrum_Entangled_condUniformX
import Definitions.hex_f1.hex_ef.Def_OptimalSpectrum_Entangled_gPoly
import Definitions.hex_14.hex_57.Def_OptimalSpectrum_Entangled_IsCondUniformSample
import Definitions.hex_cb.hex_13.Def_OptimalSpectrum_Entangled_entVar
import Definitions.hex_2f.hex_82.Def_OptimalSpectrum_Entangled_cCoef
import Theorems.hex_84.hex_59.Thm_OptimalSpectrum_Entangled_lemma_7_1
import Theorems.hex_d8.hex_f1.Thm_OptimalSpectrum_Entangled_lemma_A_1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace C72Aux

open OptimalSpectrum.Entangled

lemma natDegree_cheb_comp (k : ℕ) (a b c : ℝ) :
    ((Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (Polynomial.C a * (Polynomial.X - Polynomial.C b)) -
      Polynomial.C c).natDegree ≤ k := by
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [Polynomial.natDegree_C, max_le_iff]
  refine ⟨(Polynomial.natDegree_comp_le).trans ?_, Nat.zero_le _⟩
  rw [Polynomial.Chebyshev.natDegree_T]
  have h1 : (Polynomial.C a * (Polynomial.X - Polynomial.C b)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_X_sub_C_le _)
  simp only [Int.natAbs_natCast]
  calc k * (Polynomial.C a * (Polynomial.X - Polynomial.C b)).natDegree ≤ k * 1 := Nat.mul_le_mul_left k h1
    _ = k := mul_one k

lemma phi_deg (L : ℝ) (k : ℕ) : (phiPoly L k).natDegree ≤ k := natDegree_cheb_comp k _ _ _

lemma psi_deg (L : ℝ) (k : ℕ) : (psiPoly L k).natDegree ≤ k := natDegree_cheb_comp k _ _ _

lemma supNorm_nonneg (p : Polynomial ℝ) (r : ℕ) (L : ℝ) : 0 ≤ supNormDeriv p r L := by
  unfold supNormDeriv
  apply Real.sSup_nonneg
  rintro x ⟨y, _, rfl⟩
  exact abs_nonneg _

lemma cCoef_nonneg (s : Scheme) (d : ℕ) (L : ℝ) (hL : 0 < L) (r : ℕ) : 0 ≤ cCoef s d L r := by
  unfold cCoef
  apply mul_nonneg (by positivity)
  cases s
  · positivity
  · apply Finset.prod_nonneg; intro j _; positivity

/-- Replacing the derivative norms by upper bounds in the variance bound. -/
lemma sum_mono (s : Scheme) (d n k : ℕ) (L : ℝ) (hL : 0 < L) (p : Polynomial ℝ) (B : ℕ → ℝ)
    (hB : ∀ r, 1 ≤ r → r ≤ k → supNormDeriv p r L / r.factorial ≤ B r) :
    ∑ r ∈ Finset.Icc 1 k, cCoef s d L r / (n.choose r : ℝ) * (supNormDeriv p r L / r.factorial) ^ 2 ≤
      ∑ r ∈ Finset.Icc 1 k, cCoef s d L r / (n.choose r : ℝ) * (B r) ^ 2 := by
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_Icc] at hr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (cCoef_nonneg s d L hL r) (Nat.cast_nonneg _))
  have h0 : 0 ≤ supNormDeriv p r L / r.factorial :=
    div_nonneg (supNorm_nonneg p r L) (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ h0 (hB r hr.1 hr.2) 2

end C72Aux

open C72Aux OptimalSpectrum.Entangled in
theorem solution (d n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 0 < L)
    (Pbar ρ : Matrix (Fin d) (Fin d) ℂ) (hP : Pbar.IsHermitian) (hP2 : Pbar * Pbar = Pbar)
    (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hσL : ((L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - Pbar * ρ * Pbar).PosSemidef) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : Fin n → Ω → EuclideanSpace ℂ (Fin d)),
        IsCondUniformSample P (Pbar * ρ * Pbar) U →
        variance (fun ω => gPoly d n (phiPoly L k) fun i => condUniformX d (U i ω)) P ≤
            ∑ r ∈ Finset.Icc 1 k, cCoef Scheme.unentangled d L r / (n.choose r : ℝ) * ((4 * (k : ℝ) ^ 2 / L) ^ r / (2 * r).factorial) ^ 2 ∧
          variance (fun ω => gPoly d n (psiPoly L k) fun i => condUniformX d (U i ω)) P ≤
            ∑ r ∈ Finset.Icc 1 k, cCoef Scheme.unentangled d L r / (n.choose r : ℝ) * ((2 * (k : ℝ) / L) ^ r / r.factorial) ^ 2) ∧
    entVar d n Pbar (phiPoly L k) ρ ≤
        ∑ r ∈ Finset.Icc 1 k, cCoef Scheme.entangled d L r / (n.choose r : ℝ) * ((4 * (k : ℝ) ^ 2 / L) ^ r / (2 * r).factorial) ^ 2 ∧
    entVar d n Pbar (psiPoly L k) ρ ≤
        ∑ r ∈ Finset.Icc 1 k, cCoef Scheme.entangled d L r / (n.choose r : ℝ) * ((2 * (k : ℝ) / L) ^ r / r.factorial) ^ 2 := by
  have hA := fun r (h1 : 1 ≤ r) (h2 : r ≤ k) => lemma_A_1 L hL k r h1 h2
  have h7phi := lemma_7_1 d n k hk1 hkn L hL Pbar ρ hP hP2 hρ hσL (phiPoly L k) (phi_deg L k)
  have h7psi := lemma_7_1 d n k hk1 hkn L hL Pbar ρ hP hP2 hρ hσL (psiPoly L k) (psi_deg L k)
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ P _ U hU
    refine ⟨(h7phi.1 Ω P U hU).trans ?_, (h7psi.1 Ω P U hU).trans ?_⟩
    · exact sum_mono _ d n k L hL _ _ (fun r h1 h2 => (hA r h1 h2).1)
    · exact sum_mono _ d n k L hL _ _ (fun r h1 h2 => (hA r h1 h2).2)
  · exact h7phi.2.trans (sum_mono _ d n k L hL _ _ (fun r h1 h2 => (hA r h1 h2).1))
  · exact h7psi.2.trans (sum_mono _ d n k L hL _ _ (fun r h1 h2 => (hA r h1 h2).2))
