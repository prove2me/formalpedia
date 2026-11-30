-- Prove2me | solution 1 for MildHamilton.Main.theorem_2_3_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:38.732823+00:00
-- url     : https://prove2.me/submissions/64bf14d3-8236-49d4-a26d-4a225a1401e5

import Mathlib
import Definitions.hex_a5.hex_f5.Def_MatrixTail_Gaussian_Model
import Definitions.hex_34.hex_2f.Def_MatrixTail_Master_Model
import Theorems.hex_55.hex_9b.Thm_TroppMatrixConcentration_hermitian_bernstein

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace MHx_ME23

theorem mat_decomp {d : ℕ} {Ω : Type*} (X : Ω → Matrix (Fin d) (Fin d) ℂ) :
    X = fun ω => ∑ i, ∑ j, X ω i j • Matrix.single i j (1 : ℂ) := by
  funext ω
  conv_lhs => rw [Matrix.matrix_eq_sum_single (X ω)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

theorem integrable_of_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (X : Ω → Matrix (Fin d) (Fin d) ℂ) (h : ∀ i j, Integrable (fun ω => X ω i j) P) :
    Integrable X P := by
  rw [mat_decomp X]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).smul_const _

theorem integral_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (X : Ω → Matrix (Fin d) (Fin d) ℂ) (hX : Integrable X P) (i j : Fin d) :
    (∫ ω, X ω ∂P) i j = ∫ ω, X ω i j ∂P := by
  let Lm : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap Lm
  have := L.integral_comp_comm hX
  exact this.symm

theorem entry_sq_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (i j : Fin d) :
    ‖A i j‖ ^ 2 ≤ ((A ^ 2) i i).re := by
  have h : ((A ^ 2) i i).re = ∑ l, ‖A i l‖ ^ 2 := by
    rw [pow_two, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : A l i = star (A i l) := by rw [← hA.apply l i]
    rw [hl, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h]
  exact Finset.single_le_sum (f := fun l => ‖A i l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)

theorem meas_eq (d : ℕ) : MatrixTail.Master.instMeasurableSpaceMat d =
    (TroppMatrixConcentration.matrixMeasurableSpace : MeasurableSpace (Matrix (Fin d) (Fin d) ℂ)) := by
  have hb : @BorelSpace (Fin d → Fin d → ℂ) _ MeasurableSpace.pi := inferInstance
  exact hb.measurable_eq

end MHx_ME23

open MHx_ME23 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} [NeZero d] (X : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_herm : ∀ k ω, (X k ω).IsHermitian)
    (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, MatrixTail.Master.MatIntegrable P (X k))
    (hX2_int : ∀ k, MatrixTail.Master.MatIntegrable P (fun ω => X k ω ^ 2))
    (hX_mean : ∀ k, MatrixTail.Master.mean P (X k) = 0)
    (R : ℝ) (hR : 0 ≤ R) (hX_max : ∀ k, ∀ᵐ ω ∂P, MatrixTail.Master.lambdaMax (X k ω) ≤ R)
    (σsq : ℝ)
    (hσ : σsq = MatrixTail.Gaussian.specNorm (∑ k, MatrixTail.Master.mean P (fun ω => X k ω ^ 2)))
    (t : ℝ) (ht : 0 < t) :
    P.real {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * R * t < MatrixTail.Master.lambdaMax (∑ k, X k ω)} ≤
      (d : ℝ) * Real.exp (-t) := by
  have hInt : ∀ k, Integrable (X k) P := fun k => integrable_of_entries _ (hX_int k)
  have hInt2 : ∀ k, Integrable (fun ω => X k ω ^ 2) P := fun k => integrable_of_entries _ (hX2_int k)
  have hmean0 : ∀ k, (∫ ω, X k ω ∂P) = 0 := by
    intro k; ext i j
    rw [integral_entry _ (hInt k)]
    have := congrFun (congrFun (hX_mean k) i) j
    simpa [MatrixTail.Master.mean] using this
  have hmean2 : ∀ k, (∫ ω, X k ω ^ 2 ∂P) = MatrixTail.Master.mean P (fun ω => X k ω ^ 2) := by
    intro k; ext i j
    rw [integral_entry _ (hInt2 k)]
    rfl
  have hL2 : ∀ k, MemLp (X k) 2 P := by
    intro k
    have hent : ∀ i j, MemLp (fun ω => X k ω i j) 2 P := by
      intro i j
      have hm : AEStronglyMeasurable (fun ω => X k ω i j) P :=
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hX_meas k))).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm]
      refine Integrable.mono' ((hX2_int k i i).re) (hm.norm.pow 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact entry_sq_le _ (hX_herm k ω) i j
    rw [mat_decomp (X k)]
    refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
    exact MemLp.smul (memLp_const (Matrix.single i j (1 : ℂ))) (hent i j) (p := 2) (q := ⊤) (r := 2)
  have hX_meas' : ∀ k, @Measurable _ _ _ TroppMatrixConcentration.matrixMeasurableSpace (X k) := by
    rw [← meas_eq d]; exact hX_meas
  have hX_indep' : @iIndepFun _ _ _ _ (fun _ => TroppMatrixConcentration.matrixMeasurableSpace) X P := by
    rw [← meas_eq d]; exact hX_indep
  have H := TroppMatrixConcentration.hermitian_bernstein P X R hR hX_meas'
    (fun k => ae_of_all _ (hX_herm k)) hL2 hX_indep' hmean0 hX_max
  dsimp only at H
  obtain ⟨hv, -, htail⟩ := H
  set v := TroppMatrixConcentration.hermitianSecondMoment P (fun ω => ∑ k, X k ω) with hvdef
  have hσv : σsq = v := by
    rw [hσ, hv]
    simp_rw [hmean2]
    rfl
  have hv0 : 0 ≤ v := by
    rw [hv]; exact norm_nonneg _
  rw [← hσv] at htail
  rw [← hσv] at hv0
  set s := Real.sqrt (2 * σsq * t) + 2 / 3 * R * t with hs
  have ha0 : 0 ≤ Real.sqrt (2 * σsq * t) := Real.sqrt_nonneg _
  have ha2 : Real.sqrt (2 * σsq * t) ^ 2 = 2 * σsq * t := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by positivity
  have hsub : {ω | s < MatrixTail.Master.lambdaMax (∑ k, X k ω)} ⊆
      {ω | s ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)} := fun ω (h : s < _) =>
    show s ≤ TroppMatrixConcentration.lambdaMax _ from le_of_lt h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hexp0 : 0 ≤ (d : ℝ) * Real.exp (-t) := by positivity
  have hT := htail s hs0
  unfold TroppMatrixConcentration.bernsteinTail at hT
  split_ifs at hT with hden hszero
  · -- degenerate case: σ = 0, R = 0, s = 0
    have hR0 : R = 0 := by
      have : 2 / 3 * R * t ≤ 0 := by linarith
      nlinarith
    have hnull : P {ω | 0 < MatrixTail.Master.lambdaMax (∑ k, X k ω)} = 0 := by
      have hcov : {ω | 0 < MatrixTail.Master.lambdaMax (∑ k, X k ω)} ⊆
          ⋃ m : ℕ, {ω | (1 / ((m : ℝ) + 1)) ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)} := by
        intro ω hω
        have hω' : 0 < MatrixTail.Master.lambdaMax (∑ k, X k ω) := hω
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hω'
        exact Set.mem_iUnion.mpr ⟨m, show _ ≤ TroppMatrixConcentration.lambdaMax _ from le_of_lt hm⟩
      refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
      have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h1 := htail _ hpos.le
      unfold TroppMatrixConcentration.bernsteinTail at h1
      have hden' : σsq + R * (1 / ((m : ℝ) + 1)) / 3 = 0 := by
        rw [hR0]; nlinarith
      rw [if_pos hden', if_neg hpos.ne'] at h1
      have := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h1 ENNReal.toReal_nonneg)
      rcases this with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    have hset : {ω | s < MatrixTail.Master.lambdaMax (∑ k, X k ω)} =
        {ω | 0 < MatrixTail.Master.lambdaMax (∑ k, X k ω)} := by rw [hszero]
    rw [hset, measureReal_def, hnull, ENNReal.toReal_zero]
    exact hexp0
  · calc P.real {ω | s < MatrixTail.Master.lambdaMax (∑ k, X k ω)}
        ≤ P.real {ω | s ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)} := measureReal_mono hsub
      _ ≤ 0 := hT
      _ ≤ _ := hexp0
  · have hdenpos : 0 < σsq + R * s / 3 := by
      have : 0 ≤ σsq + R * s / 3 := by positivity
      exact lt_of_le_of_ne this (Ne.symm hden)
    calc P.real {ω | s < MatrixTail.Master.lambdaMax (∑ k, X k ω)}
        ≤ P.real {ω | s ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)} := measureReal_mono hsub
      _ ≤ _ := hT
      _ ≤ (d : ℝ) * Real.exp (-t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd0
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdenpos]
        have hsq : s ^ 2 = 2 * σsq * t + 4 / 3 * R * t * Real.sqrt (2 * σsq * t)
            + 4 / 9 * R ^ 2 * t ^ 2 := by rw [hs]; nlinarith [ha2]
        nlinarith [mul_nonneg (mul_nonneg hR ht.le) ha0]
