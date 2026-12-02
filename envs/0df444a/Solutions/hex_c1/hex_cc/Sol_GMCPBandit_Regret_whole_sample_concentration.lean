-- Prove2me | solution 1 for GMCPBandit.Regret.whole_sample_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:56:20.373661+00:00
-- url     : https://prove2.me/submissions/e60051a4-eb46-4a51-b9f0-26f23642a19a

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_d8.hex_bc.Thm_GMCPBandit_Regret_sparse_chernoff
import Theorems.hex_e0.hex_f0.Thm_GMCPBandit_Regret_integral_XR_eq

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma wsc_sum_range_eq_Icc (f : ℕ → ℝ) (T : ℕ) :
    ∑ j ∈ Finset.range T, f (j + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (k : Fin K) (φ : (Fin d → ℝ) × ℝ → ℝ) (hφ : Measurable φ) (M : ℝ)
    (hM0 : 0 < M) (hM : ∀ p, |φ p| ≤ M) (T : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * T * M) :
    P.real {ω | τ ≤ |∑ s ∈ Finset.Icc 1 T,
        (φ (X s ω, R s ω k) - ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * T * M ^ 2))) := by
  classical
  set c := ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX with hc
  set Y : ℕ → Ω → ℝ := fun j ω => φ (X (j + 1) ω, R (j + 1) ω k) - c with hY
  have hsum : ∀ ω, ∑ s ∈ Finset.Icc 1 T, (φ (X s ω, R s ω k) - c) =
      ∑ j ∈ Finset.range T, Y j ω := by
    intro ω
    rw [← wsc_sum_range_eq_Icc]
  set F : (Fin d → ℝ) × (Fin K → ℝ) × ℝ × Fin K → ℝ := fun q => φ (q.1, q.2.1 k) - c with hF
  have hFm : Measurable F :=
    (hφ.comp (measurable_fst.prodMk
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))).sub measurable_const
  have hYF : ∀ j, Y j = F ∘ (fun ω => (X (j + 1) ω, R (j + 1) ω, V (j + 1) ω, A (j + 1) ω)) := by
    intro j; funext ω; simp [hY, hF]
  have hind : iIndepFun Y P := by
    have := hprim.iIndep_time.comp (fun _ => F) (fun _ => hFm)
    convert this using 1
    funext j; exact hYF j
  have htup : ∀ j, Measurable (fun ω => (X (j + 1) ω, R (j + 1) ω, V (j + 1) ω, A (j + 1) ω)) :=
    fun j => (hprim.measurable_X (j + 1) (by omega)).prodMk ((hprim.measurable_R (j + 1) (by omega)).prodMk
      ((hprim.coins.measurable_V (j + 1) (by omega)).prodMk (hprim.coins.measurable_A (j + 1) (by omega))))
  have hYm : ∀ j, Measurable (Y j) := fun j => by rw [hYF j]; exact hFm.comp (htup j)
  have hEφ : ∀ j, ∫ ω, φ (X (j + 1) ω, R (j + 1) ω k) ∂P = c :=
    fun j => integral_XR_eq P 𝒳 PX ν g β Rmax X R V A hglm hprim (j + 1) (by omega) k φ hφ M hM
  have hcM : |c| ≤ M := by
    rw [← hEφ 0]
    calc |∫ ω, φ (X (0 + 1) ω, R (0 + 1) ω k) ∂P| ≤ ∫ ω, |φ (X (0 + 1) ω, R (0 + 1) ω k)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const M) (Filter.Eventually.of_forall fun ω => hM _)
      _ = M := by simp
  have hYbd : ∀ j ω, |Y j ω| ≤ 2 * M := by
    intro j ω
    simp only [hY]
    calc |φ (X (j + 1) ω, R (j + 1) ω k) - c| ≤ |φ (X (j + 1) ω, R (j + 1) ω k)| + |c| :=
          abs_sub _ _
      _ ≤ M + M := add_le_add (hM _) hcM
      _ = 2 * M := by ring
  have hYmean : ∀ j, ∫ ω, Y j ω ∂P = 0 := by
    intro j
    have hXRm : Measurable (fun ω => (X (j + 1) ω, R (j + 1) ω)) :=
      (hprim.measurable_X (j + 1) (by omega)).prodMk (hprim.measurable_R (j + 1) (by omega))
    have hint : Integrable (fun ω => φ (X (j + 1) ω, R (j + 1) ω k)) P :=
      Integrable.of_bound ((hφ.comp (hXRm.fst.prodMk ((measurable_pi_apply k).comp
        hXRm.snd))).aestronglyMeasurable) M (Filter.Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs] using hM _)
    simp only [hY]
    rw [integral_sub hint (integrable_const c), hEφ j]
    simp
  have hYp : ∀ j, P.real {ω | Y j ω ≠ 0} ≤ (fun _ : ℕ => (1 : ℝ)) j := by
    intro j
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans (by simp)
  have hmsum : ∑ j ∈ Finset.range T, (fun _ : ℕ => (1 : ℝ)) j ≤ (T : ℝ) := by simp
  have hM2 : (0 : ℝ) < 2 * M := by linarith
  have hτ2 : τ ≤ 2 * (T : ℝ) * (2 * M) := by linarith
  have hup := sparse_chernoff P Y hind hYm (2 * M) hM2 hYbd hYmean _ hYp (Finset.range T) T hmsum
    τ hτ hτ2
  have hindn : iIndepFun (fun j => fun ω => -Y j ω) P := by
    have := hind.comp (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
    exact this
  have hlow := sparse_chernoff P (fun j ω => -Y j ω) hindn (fun j => (hYm j).neg) (2 * M) hM2
    (fun j ω => by simpa [abs_neg] using hYbd j ω)
    (fun j => by rw [integral_neg, hYmean j, neg_zero]) _
    (fun j => by simpa [neg_ne_zero] using hYp j) (Finset.range T) T hmsum τ hτ hτ2
  have hexp : Real.exp (-(τ ^ 2 / (4 * (T : ℝ) * (2 * M) ^ 2))) =
      Real.exp (-(τ ^ 2 / (16 * (T : ℝ) * M ^ 2))) := by
    congr 1; ring
  rw [hexp] at hup hlow
  have hset : {ω | τ ≤ |∑ s ∈ Finset.Icc 1 T, (φ (X s ω, R s ω k) - c)|} ⊆
      {ω | τ ≤ ∑ j ∈ Finset.range T, Y j ω} ∪ {ω | τ ≤ ∑ j ∈ Finset.range T, -Y j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, hsum ω] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib]
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ P.real ({ω | τ ≤ ∑ j ∈ Finset.range T, Y j ω} ∪
          {ω | τ ≤ ∑ j ∈ Finset.range T, -Y j ω}) := measureReal_mono hset
    _ ≤ P.real {ω | τ ≤ ∑ j ∈ Finset.range T, Y j ω} +
          P.real {ω | τ ≤ ∑ j ∈ Finset.range T, -Y j ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

