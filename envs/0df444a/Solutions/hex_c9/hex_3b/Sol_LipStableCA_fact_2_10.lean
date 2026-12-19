-- Prove2me | solution 1 for LipStableCA.fact_2_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:52.998855+00:00
-- url     : https://prove2.me/submissions/9996207a-ccd2-4452-83d1-8eb5ddb45a64

import Definitions.hex_61.hex_99.Def_LipStableCA_Mechanism
import Definitions.hex_9b.hex_2d.Def_LipStableCA_IsMIDR
open MeasureTheory

open LipStableCA

open ComplementFreeCA.CFRounding

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

theorem solution {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (D : Set (Alloc n m → ℝ)) (hD : ∀ l ∈ D, IsLaw l)
    (hMIDR : IsMIDR (M.law μ) D)
    (hint : ∀ v, IsProfile v → ∀ i, Integrable (fun ω => M.pay v ω i) μ)
    (hpay : ∀ (i : Fin n) (v : Profile n m), IsProfile v → ∃ x, IsGreatest (othersWelfare v i '' D) x ∧
      ∫ ω, M.pay v ω i ∂μ = x - othersWelfare v i (M.law μ v)) :
    M.IsTIE μ ∧ ∀ (i : Fin n) (v : Profile n m), IsProfile v →
      0 ≤ ∫ ω, M.pay v ω i ∂μ ∧ ∫ ω, M.pay v ω i ∂μ ≤ ∫ ω, v i ((M.alloc v ω).1 i) ∂μ := by
  have splitW : ∀ (i : Fin n) (v w : Profile n m), IsProfile w →
      expectedWelfare v (M.law μ w) = (∫ ω, v i ((M.alloc w ω).1 i) ∂μ) + othersWelfare v i (M.law μ w) := by
    intro i v w hw
    rw [law_integral μ M (hM w hw) (fun T => v i (T.1 i))]
    unfold expectedWelfare othersWelfare
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    rw [← mul_add, welfare, ← Finset.add_sum_erase _ (fun j => v j (T.1 j)) (Finset.mem_univ i)]
  constructor
  · refine ⟨hint, ?_⟩
    intro i v u hv hu
    let w := Function.update v i u
    have hw : IsProfile w := valid_update hv i hu
    have eq : othersWelfare w i = othersWelfare v i := by
      funext l
      apply Finset.sum_congr rfl
      intro T _
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [w, (Finset.mem_erase.mp hj).1]
    obtain ⟨x,hx,px⟩ := hpay i v hv
    obtain ⟨y,hy,py⟩ := hpay i w hw
    rw [eq] at hy py
    have he := hx.unique hy
    have h := (hMIDR v hv).2 _ (hMIDR w hw).1
    rw [splitW i v w hw, splitW i v v hv] at h
    rw [integral_sub (law_int μ (hM w hw) (fun T => v i (T.1 i))) (hint w hw i),
      integral_sub (law_int μ (hM v hv) (fun T => v i (T.1 i))) (hint v hv i), py, px]
    linarith
  · intro i v hv
    obtain ⟨x,hx,px⟩ := hpay i v hv
    rw [px]
    constructor
    · exact sub_nonneg.mpr (hx.2 ⟨_,(hMIDR v hv).1,rfl⟩)
    · obtain ⟨l,hl,rfl⟩ := hx.1
      have h := (hMIDR v hv).2 l hl
      rw [splitW i v v hv] at h
      have hle : othersWelfare v i l ≤ expectedWelfare v l := by
        apply Finset.sum_le_sum
        intro T _
        apply mul_le_mul_of_nonneg_left _ ((hD l hl).1 T)
        unfold welfare
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hn := (hv i).2 ∅ (T.1 i) (Finset.empty_subset _)
        rw [(hv i).1] at hn
        exact le_add_of_nonneg_left hn
      linarith
