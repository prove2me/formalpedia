-- Prove2me | solution 1 for DelegUnique.condition_4_1_sufficiency_measurable
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:13:00.433748+00:00
-- url     : https://prove2.me/submissions/65121c47-13b5-4c36-ba8a-dcbe37f56086

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
open MeasureTheory
namespace DelegUnique

/-- **Condition (4.1) suffices for games with bounded measurable utilities** (arXiv:2602.21470v1,
Section 4, pp. 19–20). If the action sets are measurable spaces, utilities are bounded and
measurable, and `Φ(a) < 0` for all `a ≠ a*` for some weights `γ_i > 0`, then `a*` is a strict Nash
equilibrium and `δ_{a*}` is the unique CCE. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)] (u : ι → (∀ i, A i) → ℝ)
    (hu : IsBoundedMeasurableGame u) (aStar : ∀ i, A i) (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (hΦ : ∀ a, a ≠ aStar → localPotential u γ aStar a < 0) :
    IsStrictNE u aStar ∧ measCCE u = {Measure.dirac aStar} := by
  have hstrict : IsStrictNE u aStar := by
    intro i b hb
    set a' := Function.update aStar i b
    have ha' : a' ≠ aStar := by
      intro h; have := congr_fun h i; simp [a'] at this; exact hb this
    have hlt := hΦ a' ha'
    have hpot : localPotential u γ aStar a' = γ i * (u i a' - u i aStar) := by
      simp only [localPotential]
      rw [Finset.sum_eq_single i]
      · simp [a']
      · intro j _ hj
        have hupd : Function.update a' j (aStar j) = a' := by
          ext k
          by_cases hk : k = j
          · subst hk; simp [a', Function.update_of_ne hj]
          · simp [Function.update_of_ne hk]
        rw [hupd, sub_self, mul_zero]
      · simp
    rw [hpot] at hlt
    have hgi := hγ i
    nlinarith
  refine ⟨hstrict, ?_⟩
  have hupd_meas : ∀ (i : ι) (b : A i), Measurable (fun a : ∀ j, A j => Function.update a i b) := by
    intro i b
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i
    · subst h; simp [measurable_const]
    · simp only [Function.update_of_ne h]; exact measurable_pi_apply j
  ext μ
  simp only [measCCE, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hprob, hμ⟩
    have hint_term : ∀ i, MeasureTheory.Integrable
        (fun a => γ i * (u i a - u i (Function.update a i (aStar i)))) μ := fun i =>
      ((hμ i).1.sub ((hμ i).2 (aStar i)).1).const_mul (γ i)
    have hsum_nonneg : 0 ≤ ∫ a, localPotential u γ aStar a ∂μ := by
      have heq : ∫ a, localPotential u γ aStar a ∂μ =
          ∑ i, ∫ a, γ i * (u i a - u i (Function.update a i (aStar i))) ∂μ := by
        simp only [localPotential]
        exact MeasureTheory.integral_finset_sum _ fun i _ => hint_term i
      rw [heq]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub (hμ i).1 ((hμ i).2 (aStar i)).1]
      exact mul_nonneg (hγ i).le (sub_nonneg.2 ((hμ i).2 (aStar i)).2)
    have hneg_nonneg : ∀ a, 0 ≤ - localPotential u γ aStar a := by
      intro a
      by_cases ha : a = aStar
      · subst ha; simp [localPotential, Function.update_eq_self]
      · linarith [hΦ a ha]
    have hint_neg : MeasureTheory.Integrable (fun a => - localPotential u γ aStar a) μ := by
      have hint_pot : MeasureTheory.Integrable (fun a => localPotential u γ aStar a) μ :=
        MeasureTheory.integrable_finset_sum _ fun i _ => hint_term i
      exact hint_pot.neg
    have hint_zero : ∫ a, (- localPotential u γ aStar a) ∂μ = 0 := by
      have hle0 : ∫ a, (- localPotential u γ aStar a) ∂μ ≤ 0 := by
        rw [MeasureTheory.integral_neg]; linarith
      have hge0 : 0 ≤ ∫ a, (- localPotential u γ aStar a) ∂μ :=
        MeasureTheory.integral_nonneg hneg_nonneg
      linarith
    have hae_zero : ∀ᵐ a ∂μ, - localPotential u γ aStar a = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hneg_nonneg hint_neg).1 hint_zero
    have hae_eq : ∀ᵐ a ∂μ, a = aStar := by
      filter_upwards [hae_zero] with a ha
      by_contra hne
      linarith [hΦ a hne]
    ext s hs
    rw [MeasureTheory.Measure.dirac_apply' aStar hs]
    by_cases hmem : aStar ∈ s
    · simp only [Set.indicator_of_mem hmem, Pi.one_apply]
      have hsc : μ sᶜ = 0 := by
        have : ∀ᵐ a ∂μ, a ∈ s := hae_eq.mono fun a ha => ha ▸ hmem
        exact MeasureTheory.ae_iff.1 this
      have htot := MeasureTheory.measure_add_measure_compl (μ := μ) hs
      rw [hsc, add_zero, MeasureTheory.measure_univ] at htot
      exact htot
    · simp only [Set.indicator_of_notMem hmem]
      have : ∀ᵐ a ∂μ, a ∉ s := hae_eq.mono fun a ha => ha ▸ hmem
      have h0 : μ {a | ¬ a ∉ s} = 0 := MeasureTheory.ae_iff.1 this
      simpa using h0
  · rintro rfl
    refine ⟨inferInstance, fun i => ?_⟩
    rcases hu i with ⟨hm, C, hC⟩
    have hint_u : MeasureTheory.Integrable (u i) (MeasureTheory.Measure.dirac aStar) :=
      MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hC a)
    refine ⟨hint_u, fun b => ?_⟩
    have hm_b : Measurable (fun a : ∀ j, A j => u i (Function.update a i b)) :=
      hm.comp (hupd_meas i b)
    have hint_b : MeasureTheory.Integrable (fun a => u i (Function.update a i b))
        (MeasureTheory.Measure.dirac aStar) :=
      MeasureTheory.Integrable.of_bound hm_b.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hC _)
    refine ⟨hint_b, ?_⟩
    rw [MeasureTheory.integral_dirac' _ _ hm_b.stronglyMeasurable,
      MeasureTheory.integral_dirac' _ _ hm.stronglyMeasurable]
    by_cases hb : b = aStar i
    · subst hb; simp [Function.update_eq_self]
    · exact (hstrict i b hb).le

end DelegUnique

