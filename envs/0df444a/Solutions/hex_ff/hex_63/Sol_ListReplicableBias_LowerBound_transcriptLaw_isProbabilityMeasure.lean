-- Prove2me | solution 1 for ListReplicableBias.LowerBound.transcriptLaw_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:51.956936+00:00
-- url     : https://prove2.me/submissions/179144ac-d27e-4261-8286-0fe7ce08a030

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal
open ListReplicableBias.LowerBound

namespace FI

theorem adaptive_sum : ∀ (N : ℕ) (g : (t : Fin N) → (Fin t.val → Bool) → Bool → ℝ),
    (∀ t h, g t h true + g t h false = 1) →
    (∑ x : Fin N → Bool, ∏ t : Fin N, g t (historyPrefix x t) (x t)) = 1
  | 0, g, _ => by simp
  | N + 1, g, hg => by
    rw [← (Fin.snocEquiv (fun _ : Fin (N+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (b : Bool) (y : Fin N → Bool), ⇑(Fin.snocEquiv (fun _ : Fin (N+1) => Bool)) (b, y) =
        fun i => Fin.snoc (α := fun _ => Bool) y b i := fun _ _ => rfl
    simp only [e]
    have key : ∀ (b : Bool) (y : Fin N → Bool),
        ∏ t : Fin (N+1), g t (historyPrefix (fun i => Fin.snoc (α := fun _ => Bool) y b i) t)
          (Fin.snoc (α := fun _ => Bool) y b t) =
        (∏ t : Fin N, g t.castSucc (historyPrefix y t) (y t)) * g (Fin.last N) y b := by
      intro b y
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        simp only [Fin.snoc_castSucc]
        congr 1
        funext s
        simp only [historyPrefix]
        have : (⟨s.val, lt_trans s.isLt (Fin.castSucc t).isLt⟩ : Fin (N+1)) =
            Fin.castSucc ⟨s.val, lt_trans s.isLt t.isLt⟩ := rfl
        rw [this, Fin.snoc_castSucc]
      · simp only [Fin.snoc_last]
        congr 1
        funext s
        simp only [historyPrefix]
        have : (⟨s.val, lt_trans s.isLt (Fin.last N).isLt⟩ : Fin (N+1)) =
            Fin.castSucc ⟨s.val, s.isLt⟩ := rfl
        rw [this, Fin.snoc_castSucc]
    simp only [key]
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp_rw [← mul_add]
    have h2 : ∀ y : Fin N → Bool, g (Fin.last N) y true + g (Fin.last N) y false = 1 :=
      fun y => hg (Fin.last N) y
    simp only [h2, mul_one]
    exact adaptive_sum N (fun t => g t.castSucc) (fun t h => hg _ _)

end FI

namespace FI

theorem pathWeight_measurable {d N : ℕ} (A : SamplingAlgorithm d N) (p : Fin d → ℝ) :
    Measurable (fun z : A.Ω × (Fin N → Bool) => ENNReal.ofReal (pathWeight A p z)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  refine measurable_from_prod_countable_left fun x => ?_
  simp only [pathWeight]
  refine Finset.measurable_prod _ fun t _ => ?_
  exact (measurable_of_finite (fun c : Fin d => bernMass (p c) (x t))).comp
    (A.choose_measurable t (historyPrefix x t))

theorem total_mass {d N : ℕ} (A : SamplingAlgorithm d N) (p : Fin d → ℝ)
    (hp : p ∈ cube d 0 1) : transcriptLaw A p Set.univ = 1 := by
  rw [transcriptLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (pathWeight_measurable A p).aemeasurable]
  have inner : ∀ ω : A.Ω, ∫⁻ x, ENNReal.ofReal (pathWeight A p (ω, x)) ∂Measure.count = 1 := by
    intro ω
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg]
    · rw [← ENNReal.ofReal_one]
      congr 1
      simp only [pathWeight]
      refine adaptive_sum N (fun t h b => bernMass (p (A.choose t ω h)) b) fun t h => ?_
      simp [bernMass]
    · intro x _
      simp only [pathWeight]
      refine Finset.prod_nonneg fun t _ => ?_
      have := hp (A.choose t ω (historyPrefix x t))
      unfold bernMass; split_ifs <;> linarith [this.1, this.2]
  simp only [inner, lintegral_const, measure_univ, one_mul]

end FI

theorem solution {d N : ℕ} (A : SamplingAlgorithm d N)
    (p : Fin d → ℝ) (hp : p ∈ cube d 0 1) :
    IsProbabilityMeasure (transcriptLaw A p) :=
  ⟨FI.total_mass A p hp⟩
