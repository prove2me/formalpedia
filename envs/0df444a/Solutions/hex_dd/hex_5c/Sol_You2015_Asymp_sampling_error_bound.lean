-- Prove2me | solution 1 for You2015.Asymp.sampling_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:44:21.413116+00:00
-- url     : https://prove2.me/submissions/50e0ea48-c6f6-46a5-8f88-410cfa1d50f8

import Theorems.hex_0c.hex_53.Thm_You2015_Asymp_Lib_sampling_error_pathwise
import Theorems.hex_2e.hex_03.Thm_You2015_Asymp_Lib_sampling_martingale_isometry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Shared You2015.Asymp

namespace You2015.Asymp.Lib
theorem sebr_delta_le (τ t : ℝ≥0) (hτ : 0 < τ) : delta τ t ≤ t := by
  unfold delta
  have h := Nat.floor_le (a := t / τ) (by positivity)
  calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ t / τ * τ := by gcongr
    _ = t := div_mul_cancel₀ t hτ.ne'


variable {Ω : Type*} [mΩ : MeasurableSpace Ω]



variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- A function a.e. equal to an `𝓕 t`-measurable one is `𝓕 t`-measurable when `𝓕 0` contains
all null sets. -/
theorem sebr_meas_of_ae {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hc : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) {t : ℝ≥0} {E : Type*}
    [MeasurableSpace E] {f g : Ω → E} (hg : Measurable[𝓕 t] g) (hfg : f =ᵐ[P] g) :
    Measurable[𝓕 t] f := by
  intro B hB
  set D := {ω | f ω ≠ g ω} with hDdef
  have hD : P D = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hfg; simpa [D] using hfg
  have hDm : ∀ A ⊆ D, MeasurableSet[𝓕 t] A := fun A hA =>
    𝓕.mono bot_le _ (hc A (measure_mono_null hA hD))
  have : f ⁻¹' B = (g ⁻¹' B ∩ Dᶜ) ∪ (f ⁻¹' B ∩ D) := by
    ext ω; by_cases h : f ω = g ω <;> simp [D, h]
  rw [this]
  exact ((hg hB).inter (hDm D le_rfl).compl).union (hDm _ Set.inter_subset_right)

theorem sebr_sm_of_ae {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hc : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) {t : ℝ≥0} {n : ℕ}
    {f g : Ω → EuclideanSpace ℝ (Fin n)} (hg : StronglyMeasurable[𝓕 t] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] f :=
  (sebr_meas_of_ae hc hg.measurable hfg).stronglyMeasurable

theorem sebr_goodSet_ae (hx : IsSol S f u g τ x₀ x J) : ∀ᵐ ω ∂P, ω ∈ goodSet S f u τ x := by
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, IntegrableOn (fun s : ℝ => drift S f u τ x s.toNNReal ω)
      (Set.Icc 0 (((k : ℝ≥0)) : ℝ)) := by
    rw [ae_all_iff]; intro k; filter_upwards [hx.eq k] with ω h using h.1
  filter_upwards [hx.cont, h1] with ω hc hi
  refine ⟨hc, fun t => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (t : ℝ)
  exact (hi k).mono_set (Set.Icc_subset_Icc le_rfl (by simpa using hk))

theorem sebr_martC_ae_eq (hx : IsSol S f u g τ x₀ x J) (t : ℝ≥0) :
    martC S f u τ x₀ x t =ᵐ[P] fun ω => ∑ k, J k t ω := by
  filter_upwards [sebr_goodSet_ae hx, hx.eq t] with ω hω he
  unfold martC; simp only [hω, if_true]; rw [he.2]; abel

theorem sebr_martC_adapted (hx : IsSol S f u g τ x₀ x J) (t : ℝ≥0) :
    StronglyMeasurable[S.𝓕 t] (martC S f u τ x₀ x t) := by
  refine sebr_sm_of_ae S.usual.2 ?_ (sebr_martC_ae_eq hx t)
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hx.ito k).2.2.1 t

end You2015.Asymp.Lib

open You2015.Asymp.Lib

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ t : ℝ≥0, ∫⁻ ω, ‖x t ω - x (You2015.Shared.delta τ t) ω‖ₑ ^ 2 ∂P ≤
      2 * ∫⁻ ω, ∫⁻ s in Set.Icc (You2015.Shared.delta τ t : ℝ) t,
        ((τ : ℝ≥0∞) * ‖(f (x s.toNNReal ω) (S.r s.toNNReal ω) s.toNNReal + u (x (You2015.Shared.delta τ s.toNNReal) ω) (S.r s.toNNReal ω) s.toNNReal)‖ₑ ^ 2
          + ∑ k, ‖(g (x s.toNNReal ω) (S.r s.toNNReal ω) s.toNNReal k)‖ₑ ^ 2) ∂volume ∂P := by
  intro t
  obtain ⟨J, hJ⟩ := isSol_of_solves hx
  set d := delta τ t with hd
  have hdt : d ≤ t := sebr_delta_le τ t hτ
  set A : Ω → ℝ≥0∞ := fun ω =>
    (τ : ℝ≥0∞) * ∫⁻ s in Set.Icc (d : ℝ) t, ‖drift S f u τ x s.toNNReal ω‖ₑ ^ 2 with hA
  set B : Ω → ℝ≥0∞ := fun ω => ∫⁻ v in Set.Ioc (d : ℝ) t,
      ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 with hB
  have hMm : Measurable (fun ω =>
      ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω‖ₑ ^ 2) := by
    have h1 := (sebr_martC_adapted hJ t).measurable.mono (S.𝓕.le t) le_rfl
    have h2 := (sebr_martC_adapted hJ d).measurable.mono (S.𝓕.le d) le_rfl
    exact ((h1.sub h2).enorm).pow_const 2
  calc ∫⁻ ω, ‖x t ω - x d ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * A ω + 2 * ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω‖ₑ ^ 2) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [sebr_goodSet_ae hJ] with ω hω
        exact sampling_error_pathwise (x₀ := x₀) hτ hω t
    _ = 2 * ∫⁻ ω, A ω ∂P + 2 * ∫⁻ ω, B ω ∂P := by
        rw [lintegral_add_right _ (hMm.const_mul 2), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul _ hMm, sampling_martingale_isometry hJ hdt]
    _ = 2 * (∫⁻ ω, A ω ∂P + ∫⁻ ω, B ω ∂P) := by ring
    _ ≤ 2 * ∫⁻ ω, (A ω + B ω) ∂P := by gcongr (2 : ℝ≥0∞) * ?_; exact le_lintegral_add _ _
    _ ≤ _ := by
        gcongr with ω
        simp only [hA, hB]
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        calc _ ≤ (∫⁻ s in Set.Icc (d : ℝ) t, (τ : ℝ≥0∞) * ‖drift S f u τ x s.toNNReal ω‖ₑ ^ 2)
              + ∫⁻ v in Set.Icc (d : ℝ) t,
                ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 := by
              gcongr _ + ?_
              exact lintegral_mono_set Set.Ioc_subset_Icc_self
          _ ≤ _ := le_lintegral_add _ _

