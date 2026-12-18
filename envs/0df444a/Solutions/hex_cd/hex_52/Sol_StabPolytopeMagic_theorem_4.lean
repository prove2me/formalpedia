-- Prove2me | solution 1 for StabPolytopeMagic.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:37:01.204917+00:00
-- url     : https://prove2.me/submissions/22fd196b-9861-4844-90e9-de1d58079d8a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7b.hex_ab.Thm_StabPolytopeMagic_eq_D9_D10

set_option autoImplicit false

open StabPolytopeMagic
open MeasureTheory Filter Topology Matrix

namespace TH4

open QAlgorithms
open scoped ComplexConjugate

instance matBorel5 {ι : Type} [Fintype ι] : BorelSpace (Matrix ι ι ℂ) :=
  inferInstanceAs (BorelSpace (ι → ι → ℂ))

instance matSC5 {ι : Type} [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))

theorem amp_cont {R : Type} [Fintype R] {k : ℕ} (a : R) (j : Fin k) :
    Continuous (fun v : Metric.sphere (0 : PureSpace R k) 1 => amplitude v.1 a j) := by
  have : (fun v : Metric.sphere (0 : PureSpace R k) 1 => amplitude v.1 a j) =
      fun v => (((v.1).ofLp (a, j, 0) : ℝ) : ℂ) + (((v.1).ofLp (a, j, 1) : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [amplitude]
  rw [this]; fun_prop

theorem rs_cont {R : Type} [Fintype R] {k : ℕ} :
    Continuous (fun v : Metric.sphere (0 : PureSpace R k) 1 => reducedState v.1) := by
  apply continuous_matrix
  intro a b
  simp only [reducedState, Matrix.of_apply]
  apply continuous_finsetSum
  intro j _
  exact (amp_cont a j).mul (Complex.continuous_conj.comp (amp_cont b j))

theorem rs_herm {R : Type} [Fintype R] {k : ℕ} (v : PureSpace R k) :
    (reducedState v).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, reducedState, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_conj]
  ring

theorem rs_trace {R : Type} [Fintype R] {k : ℕ} (v : Metric.sphere (0 : PureSpace R k) 1) :
    trace (reducedState v.1) = 1 := by
  have h1 : ‖(v : PureSpace R k)‖ = 1 := by simp
  have h2 := EuclideanSpace.real_norm_sq_eq (v : PureSpace R k)
  rw [h1, one_pow] at h2
  simp only [Matrix.trace, Matrix.diag, reducedState, Matrix.of_apply]
  have e : ∀ (a : R) (j : Fin k), amplitude v.1 a j * conj (amplitude v.1 a j) =
      ((((v.1).ofLp (a, j, 0)) ^ 2 + ((v.1).ofLp (a, j, 1)) ^ 2 : ℝ) : ℂ) := by
    intro a j; rw [Complex.mul_conj, Complex.normSq_apply]; simp [amplitude]; ring
  simp only [e]
  have h4 : ∑ p : R × Fin k × Fin 2, ((v.1).ofLp p) ^ 2 =
      ∑ a : R, ∑ j : Fin k, (((v.1).ofLp (a, j, 0)) ^ 2 + ((v.1).ofLp (a, j, 1)) ^ 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
  have h3 : ∑ a : R, ∑ j : Fin k, (((v.1).ofLp (a, j, 0)) ^ 2 + ((v.1).ofLp (a, j, 1)) ^ 2) =
      (1 : ℝ) := h4.symm.trans h2.symm
  exact_mod_cast h3

theorem toSphere_univ_ne_zero {ι : Type} [Fintype ι] [Nonempty ι] :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  have h1 : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal) ≠ 0 := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := Module.finrank_pos
    exact_mod_cast this.ne'
  exact mul_ne_zero h1 (Metric.measure_ball_pos volume _ one_pos).ne'

theorem toSphere_univ_ne_top {ι : Type} [Fintype ι] :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ ⊤ :=
  measure_ne_top _ _

theorem usphere_univ {ι : Type} [Fintype ι] [Nonempty ι] :
    uniformSphere (EuclideanSpace ℝ ι) Set.univ = 1 := by
  unfold uniformSphere
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel toSphere_univ_ne_zero
    toSphere_univ_ne_top]

theorem induced_univ {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {k : ℕ} (hk : 1 ≤ k) :
    inducedMeasure R k Set.univ = 1 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold inducedMeasure
  rw [Measure.map_apply rs_cont.measurable MeasurableSet.univ, Set.preimage_univ, usphere_univ]

theorem paulinorm_cont (n : ℕ) : Continuous (paulinorm n) := by
  unfold paulinorm
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
    ((continuous_const.matrix_mul continuous_id).matrix_trace).norm)

theorem prob_gt (n k : ℕ) (hk : 1 ≤ k) :
    (inducedMeasure (Qubits n) k {ρ | 1 < paulinorm n ρ}).toReal =
      1 - (inducedMeasure (Qubits n) k {ρ | paulinorm n ρ ≤ 1}).toReal := by
  haveI : Nonempty (Qubits n) := ⟨fun _ => false⟩
  haveI : IsProbabilityMeasure (inducedMeasure (Qubits n) k) := ⟨induced_univ hk⟩
  have hm : MeasurableSet {ρ : Matrix (Qubits n) (Qubits n) ℂ | paulinorm n ρ ≤ 1} :=
    (isClosed_le (paulinorm_cont n) continuous_const).measurableSet
  have hc : {ρ : Matrix (Qubits n) (Qubits n) ℂ | 1 < paulinorm n ρ} =
      {ρ : Matrix (Qubits n) (Qubits n) ℂ | paulinorm n ρ ≤ 1}ᶜ := by
    ext ρ; simp
  rw [hc, prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

theorem prob_le_one' (n k : ℕ) (hk : 1 ≤ k) (s : Set (Matrix (Qubits n) (Qubits n) ℂ)) :
    (inducedMeasure (Qubits n) k s).toReal ≤ 1 := by
  haveI : Nonempty (Qubits n) := ⟨fun _ => false⟩
  haveI : IsProbabilityMeasure (inducedMeasure (Qubits n) k) := ⟨induced_univ hk⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem exp_tendsto (C c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => C * Real.exp (-(c * (2 : ℝ) ^ n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => c * (2 : ℝ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hc
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [mul_zero] at h2
  exact h2

end TH4

/-- Theorem 4 (Pauli norm detection transition), arXiv:2609.03944v3, p. 4. -/
theorem solution (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) :
    ((∀ᶠ n in atTop, (k n : ℝ) ≤ (1 - ε) * (2 * (2 : ℝ) ^ n / Real.pi)) →
      Tendsto (fun n => (inducedMeasure (QAlgorithms.Qubits n) (k n)
        {ρ | 1 < paulinorm n ρ}).toReal) atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, (1 + ε) * (2 * (2 : ℝ) ^ n / Real.pi) ≤ (k n : ℝ)) →
      Tendsto (fun n => (inducedMeasure (QAlgorithms.Qubits n) (k n)
        {ρ | 1 < paulinorm n ρ}).toReal) atTop (𝓝 0)) := by
  obtain ⟨C, _, hD⟩ := StabPolytopeMagic.eq_D9_D10
  obtain ⟨c, hc, n₀, hb⟩ := hD ε hε
  have hlim := TH4.exp_tendsto C c hc
  constructor
  · intro hev
    have hlow : ∀ᶠ n in atTop, 1 - C * Real.exp (-(c * (2 : ℝ) ^ n)) ≤
        (inducedMeasure (QAlgorithms.Qubits n) (k n) {ρ | 1 < paulinorm n ρ}).toReal := by
      filter_upwards [hev, eventually_ge_atTop n₀] with n h1 h2
      rw [TH4.prob_gt n (k n) (hk n)]
      have := (hb n h2 (k n) (hk n)).1 h1
      linarith
    have hup : ∀ᶠ n in atTop,
        (inducedMeasure (QAlgorithms.Qubits n) (k n) {ρ | 1 < paulinorm n ρ}).toReal ≤ 1 :=
      Eventually.of_forall fun n => TH4.prob_le_one' n (k n) (hk n) _
    have hg : Tendsto (fun n : ℕ => 1 - C * Real.exp (-(c * (2 : ℝ) ^ n))) atTop (𝓝 1) := by
      have := hlim.const_sub 1
      rwa [sub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds hlow hup
  · intro hev
    have hlow : ∀ᶠ n in atTop, (0 : ℝ) ≤
        (inducedMeasure (QAlgorithms.Qubits n) (k n) {ρ | 1 < paulinorm n ρ}).toReal :=
      Eventually.of_forall fun n => ENNReal.toReal_nonneg
    have hup : ∀ᶠ n in atTop,
        (inducedMeasure (QAlgorithms.Qubits n) (k n) {ρ | 1 < paulinorm n ρ}).toReal ≤
          C * Real.exp (-(c * (2 : ℝ) ^ n)) := by
      filter_upwards [hev, eventually_ge_atTop n₀] with n h1 h2
      exact (hb n h2 (k n) (hk n)).2 h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup
