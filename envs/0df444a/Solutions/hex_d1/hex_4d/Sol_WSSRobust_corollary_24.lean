-- Prove2me | solution 1 for WSSRobust.corollary_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:46:01.962532+00:00
-- url     : https://prove2.me/submissions/5e45b618-54a6-43f2-b6cf-a6894bdf2fd7

import Mathlib
import Definitions.hex_b7.hex_82.Def_WSSRobust_RandomNoise
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

open WSSRobust
open QAlgorithms QAlgorithms.Schur

namespace Cor24Aux

open Matrix

/-- Entries of a density matrix have modulus at most one. -/
lemma density_entry_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : IsDensityMatrix M) (a b : ι) : ‖M a b‖ ≤ 1 := by
  obtain ⟨hpsd, htr⟩ := hM
  have hH := hpsd.1
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hrow : ∀ c k, ‖U c k‖ ≤ 1 := by
    intro c k
    have h1 : (U * star U) c c = 1 := by rw [hUU, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    have h2 : ∑ j, ‖U c j‖ ^ 2 = 1 := by
      have e : ∑ j, U c j * star U j c = ∑ j, ((‖U c j‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e] at h1
      exact_mod_cast h1
    have h3 : ‖U c k‖ ^ 2 ≤ 1 := by
      rw [← h2]
      exact Finset.single_le_sum (f := fun j => ‖U c j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    nlinarith [norm_nonneg (U c k)]
  have hspec : M a b = ∑ k, U a k * (hH.eigenvalues k : ℂ) * star (U b k) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    rfl
  have hsum : ∑ k, hH.eigenvalues k = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [htr] at h1
    have h2 := congrArg Complex.re h1
    simp at h2
    linarith
  rw [hspec]
  calc ‖∑ k, U a k * (hH.eigenvalues k : ℂ) * star (U b k)‖
      ≤ ∑ k, ‖U a k * (hH.eigenvalues k : ℂ) * star (U b k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, hH.eigenvalues k := by
        apply Finset.sum_le_sum
        intro k _
        have hk := hpsd.eigenvalues_nonneg k
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hk]
        have ha := hrow a k
        have hb := hrow b k
        calc ‖U a k‖ * hH.eigenvalues k * ‖U b k‖ ≤ 1 * hH.eigenvalues k * 1 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right ha hk) hb (norm_nonneg _)
              positivity
          _ = hH.eigenvalues k := by ring
    _ = 1 := hsum

variable {d n : ℕ}

lemma outcomeProb_eq (ω : Op d n) (lam : Partition d n) :
    outcomeProb ω lam = (∑ x, ∑ y, isotypicProjector lam x y * ω y x).re := by
  simp [outcomeProb, effectProb, Matrix.trace, Matrix.mul_apply]

variable {Ω : Type*} [MeasurableSpace Ω]

lemma realized_apply (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (ω : Ω) (x y : Fin n → Fin d) :
    realizedInput ρs ω x y = ∏ i, ρs i ω (x i) (y i) := rfl

lemma term_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (hin : IsRandomProductInput P ρs)
    (x y : Fin n → Fin d) :
    Integrable (fun ω => ∏ i, ρs i ω (y i) (x i)) P := by
  refine Integrable.of_bound ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    exact (measurable_pi_apply (x i)).comp ((measurable_pi_apply (y i)).comp (hin.1 i))
  · filter_upwards [hin.2.2] with ω hω
    rw [norm_prod]
    apply Finset.prod_le_one (fun i _ => norm_nonneg _)
    intro i _
    exact density_entry_le_one _ (hω i) (y i) (x i)

lemma term_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (hin : IsRandomProductInput P ρs)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hunb : IsUnbiased P ρs ρ) (x y : Fin n → Fin d) :
    ∫ ω, ∏ i, ρs i ω (y i) (x i) ∂P = ∏ i, ρ (y i) (x i) := by
  have h := hin.2.1.integral_fun_prod_comp
    (f := fun i (M : Fin d → Fin d → ℂ) => M (y i) (x i))
    (fun i => (hin.1 i).aemeasurable)
    (fun i => Continuous.aestronglyMeasurable (by fun_prop))
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  have e := congrFun (congrFun (hunb i) (y i)) (x i)
  simpa [noiseAverage] using e

lemma outcome_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (hin : IsRandomProductInput P ρs)
    (lam : Partition d n) :
    Integrable (fun ω => ∑ x, ∑ y, isotypicProjector lam x y * ∏ i, ρs i ω (y i) (x i)) P := by
  apply integrable_finset_sum
  intro x _
  apply integrable_finset_sum
  intro y _
  exact (term_integrable P ρs hin x y).const_mul _

lemma outcome_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (hin : IsRandomProductInput P ρs)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hunb : IsUnbiased P ρs ρ) (lam : Partition d n) :
    ∫ ω, outcomeProb (realizedInput ρs ω) lam ∂P = outcomeProb (piKron n ρ) lam := by
  simp only [outcomeProb_eq, realized_apply]
  have h := integral_re (𝕜 := ℂ) (outcome_integrable P ρs hin lam)
  simp only [RCLike.re_to_complex] at h
  rw [h]
  congr 1
  have hint1 : ∀ x ∈ (Finset.univ : Finset (Fin n → Fin d)), Integrable
      (fun ω => ∑ y, isotypicProjector lam x y * ∏ i, ρs i ω (y i) (x i)) P :=
    fun x _ => integrable_finset_sum _ (fun y _ => (term_integrable P ρs hin x y).const_mul _)
  rw [integral_finset_sum Finset.univ hint1]
  apply Finset.sum_congr rfl
  intro x _
  have hint2 : ∀ y ∈ (Finset.univ : Finset (Fin n → Fin d)), Integrable
      (fun ω => isotypicProjector lam x y * ∏ i, ρs i ω (y i) (x i)) P :=
    fun y _ => (term_integrable P ρs hin x y).const_mul _
  rw [integral_finset_sum Finset.univ hint2]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_const_mul, term_integral P ρs hin ρ hunb x y]
  rfl

lemma outcome_integrable_re (P : Measure Ω) [IsProbabilityMeasure P]
    (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (hin : IsRandomProductInput P ρs)
    (lam : Partition d n) :
    Integrable (fun ω => outcomeProb (realizedInput ρs ω) lam) P := by
  simp only [outcomeProb_eq, realized_apply]
  exact (outcome_integrable P ρs hin lam).re

/-- `|P(λ; ς^{⊗n})| ≤ Σ_{x,y} |(Π_λ)_{xy}|` for every state `ς`. -/
lemma outcome_abs_le (ς : Matrix (Fin d) (Fin d) ℂ) (hς : IsDensityMatrix ς)
    (lam : Partition d n) :
    |outcomeProb (piKron n ς) lam| ≤ ∑ x, ∑ y, ‖isotypicProjector lam x y‖ := by
  rw [outcomeProb_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  have hp : ‖piKron n ς y x‖ ≤ 1 := by
    show ‖∏ i, ς (y i) (x i)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one (fun i _ => norm_nonneg _)
      (fun i _ => density_entry_le_one ς hς (y i) (x i))
  calc ‖isotypicProjector lam x y‖ * ‖piKron n ς y x‖ ≤ ‖isotypicProjector lam x y‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = ‖isotypicProjector lam x y‖ := mul_one _

lemma rowLen_le (lam : Partition d n) (i : ℕ) : lam.val.rowLen i ≤ n := by
  rw [YoungDiagram.rowLen_eq_card]
  calc (lam.val.row i).card ≤ lam.val.cells.card := Finset.card_filter_le _ _
    _ = n := lam.2.1

lemma spec_abs_le (ς : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : |spec ς i| ≤ 1 := by
  unfold spec
  split_ifs with h
  · obtain ⟨⟨_, hnn, hs⟩, _⟩ := h.choose_spec
    rw [abs_of_nonneg (hnn i), ← hs]
    exact Finset.single_le_sum (f := fun j => h.choose j) (fun j _ => hnn j) (Finset.mem_univ i)
  · simp

lemma loss_nonneg (q : Fin d → ℝ) (lam : Partition d n) : 0 ≤ loss q lam := by
  unfold WSSRobust.loss WSSRobust.tvDist
  positivity

lemma loss_le (hn : 1 ≤ n) (ς : Matrix (Fin d) (Fin d) ℂ) (lam : Partition d n) :
    loss (spec ς) lam ≤ d := by
  unfold WSSRobust.loss WSSRobust.tvDist
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i : Fin d, |WSSRobust.estimate lam i - spec ς i| ≤ 2 := by
    intro i
    have h1 : |WSSRobust.estimate lam i| ≤ 1 := by
      simp only [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
      rw [abs_div, abs_of_pos hnpos, Nat.abs_cast, div_le_one hnpos]
      exact_mod_cast rowLen_le lam i
    calc |WSSRobust.estimate lam i - spec ς i| ≤ |WSSRobust.estimate lam i| + |spec ς i| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 (spec_abs_le ς i)
      _ = 2 := by norm_num
  have hs : ∑ i, |WSSRobust.estimate lam i - spec ς i| ≤ ∑ _i : Fin d, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

end Cor24Aux

open Cor24Aux in
/-- Corollary 24 (Unbiased noise costs nothing on average), arXiv:2610.03582v3, p. 15. Under
unbiased random product noise (`E_noise[ρ_i] = ρ` for every `i`) the marginal outcome law is the
noiseless one, `E_noise[P(λ; ρ_1 ⊗ ⋯ ⊗ ρ_n)] = P(λ; ρ^{⊗n})` for every `λ`, and hence
`E_noise E_meas[½‖p̂ − p‖₁] = E^{ρ^{⊗n}}_meas[½‖λ/n − p‖₁] ≤ η(n, d)`. -/
theorem solution {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρs : Fin n → Ω → Fin d → Fin d → ℂ)
    (hin : IsRandomProductInput P ρs) (hunb : IsUnbiased P ρs ρ) :
    (∀ lam : Partition d n,
      ∫ ω, outcomeProb (realizedInput ρs ω) lam ∂P = outcomeProb (piKron n ρ) lam) ∧
    jointExp P ρs (loss (spec ρ)) = expMeas (piKron n ρ) (loss (spec ρ)) ∧
    expMeas (piKron n ρ) (loss (spec ρ)) ≤ eta n d := by
  have part1 := outcome_integral P ρs hin ρ hunb
  refine ⟨part1, ?_, ?_⟩
  · unfold jointExp expMeas
    rw [integral_finset_sum _ (fun lam _ => (outcome_integrable_re P ρs hin lam).const_mul _)]
    apply Finset.sum_congr rfl
    intro lam _
    rw [integral_const_mul, part1 lam]
  · -- the supremum defining `η(n, d)` is bounded above
    set B : ℝ := ∑ lam : Partition d n, (d : ℝ) * ∑ x, ∑ y, ‖isotypicProjector lam x y‖ with hB
    have hbound : ∀ ς : {ς : Matrix (Fin d) (Fin d) ℂ // IsDensityMatrix ς},
        expMeas (piKron n ς.1) (loss (spec ς.1)) ≤ B := by
      rintro ⟨ς, hς⟩
      unfold expMeas
      apply Finset.sum_le_sum
      intro lam _
      have h1 := loss_nonneg (spec ς) lam
      have h2 := loss_le hn ς lam
      have h3 := outcome_abs_le ς hς lam
      calc loss (spec ς) lam * outcomeProb (piKron n ς) lam
          ≤ loss (spec ς) lam * |outcomeProb (piKron n ς) lam| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) h1
        _ ≤ (d : ℝ) * ∑ x, ∑ y, ‖isotypicProjector lam x y‖ :=
            mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have hbdd : BddAbove (Set.range fun ς : {ς : Matrix (Fin d) (Fin d) ℂ // IsDensityMatrix ς} =>
        expMeas (piKron n ς.1) (loss (spec ς.1))) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨ς, rfl⟩
      exact hbound ς
    exact le_ciSup hbdd (⟨ρ, hρ⟩ : {ς : Matrix (Fin d) (Fin d) ℂ // IsDensityMatrix ς})
