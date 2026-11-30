-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.matrix_bernstein_fact31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:19.254893+00:00
-- url     : https://prove2.me/submissions/7b99b481-3c95-4138-83e0-7bf132940ea9

import Mathlib
import Theorems.hex_55.hex_9b.Thm_TroppMatrixConcentration_hermitian_bernstein
import Theorems.hex_87.hex_0a.Thm_QuantumOnePCA369_PauliPCA_bernstein_radius_inversion
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA.MBaux
open Matrix
variable {d : ℕ}
theorem lambdaMax_le_norm [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) :
    TroppMatrixConcentration.lambdaMax A ≤ ‖A‖ := by
  unfold TroppMatrixConcentration.lambdaMax
  apply Real.sSup_le _ (norm_nonneg _)
  intro r hr
  have hc : (algebraMap ℝ ℂ r) ∈ spectrum ℂ A := (spectrum.algebraMap_mem_iff ℂ).2 hr
  have := spectrum.norm_le_norm_of_mem hc
  simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at this
  exact le_trans (le_abs_self r) this
theorem norm_le_of_lambdaMax [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (h1 : TroppMatrixConcentration.lambdaMax A ≤ t)
    (h2 : TroppMatrixConcentration.lambdaMax (-A) ≤ t) : ‖A‖ ≤ t := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  have hfin' : (spectrum ℝ (-A)).Finite := Matrix.finite_real_spectrum
  have key : ∀ k ∈ spectrum ℂ A, ‖k‖ ≤ t := by
    intro k hk
    have hkre : k = (k.re : ℂ) := hsa.mem_spectrum_eq_re hk
    have hr : k.re ∈ spectrum ℝ A := by
      rw [← spectrum.algebraMap_mem_iff ℂ]; simpa [← hkre] using hk
    have hr' : -k.re ∈ spectrum ℝ (-A) := by
      rw [← spectrum.neg_eq] ; simpa using hr
    have a1 : k.re ≤ t := le_trans (le_csSup hfin.bddAbove hr) h1
    have a2 : -k.re ≤ t := le_trans (le_csSup hfin'.bddAbove hr') h2
    rw [hkre, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hsr := hsa.spectralRadius_eq_nnnorm
  have hle : spectralRadius ℂ A ≤ ENNReal.ofReal t := by
    apply iSup₂_le
    intro k hk
    have e : (‖k‖₊ : ENNReal) = ENNReal.ofReal ‖k‖ := by rw [ofReal_norm]; rfl
    rw [e]
    exact ENNReal.ofReal_le_ofReal (key k hk)
  rw [hsr] at hle
  have : (‖A‖₊ : ENNReal) = ENNReal.ofReal ‖A‖ := by rw [ofReal_norm]; rfl
  rw [this] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ht).1 hle
theorem tail_le [NeZero d] (v α2 B t : ℝ) (hv : 0 ≤ v) (hvα : v ≤ α2) (hα : 0 < α2) (hB : 0 ≤ B)
    (ht : 0 ≤ t) :
    TroppMatrixConcentration.bernsteinTail d v B t ≤
      d * Real.exp (-(t ^ 2 / 2) / (α2 + B * t / 3)) := by
  unfold TroppMatrixConcentration.bernsteinTail
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  split_ifs with h0 h1
  · subst h1; simp
  · positivity
  · have hpos : 0 < v + B * t / 3 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    apply mul_le_mul_of_nonneg_left _ hd
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) hpos (by linarith)
theorem fact31 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} [NeZero d] (X : Fin N → Ω → Matrix (Fin d) (Fin d) ℂ) (B α2 δ : ℝ)
    (hB : 0 ≤ B) (hα : 0 < α2) (hδ : 0 < δ) (hδd : δ ≤ 2 * d)
    (hMeas : ∀ k, Measurable (X k)) (hHerm : ∀ k ω, (X k ω).IsHermitian)
    (hInd : iIndepFun X μ) (hMean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (hbd : ∀ k ω, ‖X k ω‖ ≤ B) (hVar : ‖∑ k, ∫ ω, X k ω ^ 2 ∂μ‖ ≤ α2) :
    (μ {ω | 2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ)) <
        ‖∑ k, X k ω‖}).toReal ≤ δ := by
  set t := 2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ)) with ht
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hlog : 0 ≤ Real.log (2 * d / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have ht0 : 0 ≤ t := by positivity
  have side : ∀ Z : Fin N → Ω → Matrix (Fin d) (Fin d) ℂ, (∀ k, Measurable (Z k)) →
      (∀ k ω, (Z k ω).IsHermitian) → iIndepFun Z μ → (∀ k, ∫ ω, Z k ω ∂μ = 0) →
      (∀ k ω, ‖Z k ω‖ ≤ B) → ‖∑ k, ∫ ω, Z k ω ^ 2 ∂μ‖ ≤ α2 →
      (μ {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, Z k ω)}).toReal ≤
        d * Real.exp (-(t ^ 2 / 2) / (α2 + B * t / 3)) := by
    intro Z hZm hZH hZi hZ0 hZb hZv
    obtain ⟨hv, -, htail⟩ := TroppMatrixConcentration.hermitian_bernstein μ Z B hB hZm
      (fun k => Filter.Eventually.of_forall (hZH k))
      (fun k => MemLp.of_bound (hZm k).aestronglyMeasurable B (Filter.Eventually.of_forall (hZb k)))
      hZi hZ0 (fun k => Filter.Eventually.of_forall fun ω => le_trans (lambdaMax_le_norm _) (hZb k ω))
    refine le_trans (htail t ht0) ?_
    rw [hv]
    exact tail_le _ α2 B t (norm_nonneg _) hZv hα hB ht0
  have t1 := side X hMeas hHerm hInd hMean hbd hVar
  have t2 := side (fun k ω => -X k ω) (fun k => (hMeas k).neg) (fun k ω => (hHerm k ω).neg)
    (hInd.comp (fun _ => fun A => -A) (fun _ => measurable_neg))
    (fun k => by rw [integral_neg, hMean k, neg_zero]) (fun k ω => by rw [norm_neg]; exact hbd k ω)
    (by simpa [neg_sq] using hVar)
  have hsub : {ω | t < ‖∑ k, X k ω‖} ⊆
      {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)} ∪
      {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, (fun k ω => -X k ω) k ω)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
    have hSH : (∑ k, X k ω).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl (fun k _ => hHerm k ω)
    have hn : ‖∑ k, X k ω‖ ≤ t := by
      apply norm_le_of_lambdaMax _ hSH t ht0 hcon.1.le
      rw [← Finset.sum_neg_distrib]; exact hcon.2.le
    linarith
  have hinv := bernstein_radius_inversion d B α2 δ hdpos hB hα hδ hδd
  calc (μ {ω | t < ‖∑ k, X k ω‖}).toReal
      ≤ (μ ({ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)} ∪
          {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, (fun k ω => -X k ω) k ω)})).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (μ {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, X k ω)}).toReal +
        (μ {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, (fun k ω => -X k ω) k ω)}).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono (by finiteness) (measure_union_le _ _)
    _ ≤ d * Real.exp (-(t ^ 2 / 2) / (α2 + B * t / 3)) + d * Real.exp (-(t ^ 2 / 2) / (α2 + B * t / 3)) :=
        add_le_add t1 t2
    _ = 2 * d * Real.exp (-(t ^ 2 / 2) / (α2 + B * t / 3)) := by ring
    _ ≤ δ := by
        have e : -(t ^ 2 / 2) / (α2 + B * t / 3) = -(t ^ 2 / 2) / (α2 + B * t / 3) := rfl
        simpa [ht] using hinv
end QuantumOnePCA369.PauliPCA.MBaux
open MeasureTheory ProbabilityTheory in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {d N : ℕ} [NeZero d] (X : Fin N → Ω → Matrix (Fin d) (Fin d) ℂ) (B α2 δ : ℝ), 0 ≤ B → 0 < α2 → 0 < δ → δ ≤ 2 * d → (∀ k, Measurable (X k)) → (∀ k ω, (X k ω).IsHermitian) → iIndepFun X μ → (∀ k, ∫ ω, X k ω ∂μ = 0) → (∀ k ω, ‖X k ω‖ ≤ B) → ‖∑ k, ∫ ω, X k ω ^ 2 ∂μ‖ ≤ α2 → (μ {ω | 2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ)) < ‖∑ k, X k ω‖}).toReal ≤ δ := by
  intro Ω _ μ _ d N _ X B α2 δ hB hα hδ hδd hMeas hHerm hInd hMean hbd hVar
  exact QuantumOnePCA369.PauliPCA.MBaux.fact31 μ X B α2 δ hB hα hδ hδd hMeas hHerm hInd hMean hbd hVar
