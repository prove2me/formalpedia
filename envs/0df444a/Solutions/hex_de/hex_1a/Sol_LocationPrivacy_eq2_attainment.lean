-- Prove2me | solution 1 for LocationPrivacy.eq2_attainment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:10.174616+00:00
-- url     : https://prove2.me/submissions/95a55d73-bffa-43ba-841d-3b73f971e58e

import Mathlib
import Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem

open MeasureTheory ProbabilityTheory
open LocationPrivacy

theorem solution {𝒳 Ω A : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω] [Fintype A]
    [Nonempty A] [LinearOrder A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Measure (𝒳 × Ω)) (r : A → Ω → ℝ) (q : Kernel 𝒳 Ω)
    (hp : IsDecisionProblem p r) (hq : IsPosterior p q) :
    Measurable (optPolicy q r) ∧
      (∀ π : 𝒳 → A, Measurable π → value p r π ≤ value p r (optPolicy q r)) ∧
      value p r (optPolicy q r) = valueOfInfo p r ∧
      ∀ π : 𝒳 → A, Measurable π →
        (∀ᵐ x ∂p.fst, ∀ a, postReward q r a x ≤ postReward q r (π x) x) →
          value p r π = valueOfInfo p r := by
  classical
  obtain ⟨hprob, hr⟩ := hp
  obtain ⟨hqm, hpq⟩ := hq
  set F : A → 𝒳 → ℝ := fun a x => postReward q r a x with hF
  -- measurability of the posterior expected rewards
  have hFm : ∀ a, Measurable (F a) := fun a =>
    (((hr a).1.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (κ := q)).measurable
  -- the optimal action maximizes
  have hopt_max : ∀ x b, F b x ≤ F (optPolicy q r x) x := by
    intro x b
    have hmem := Finset.min'_mem (argmaxSet fun a => postReward q r a x) (argmaxSet_nonempty _)
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem b
  -- characterization of optPolicy
  have key : ∀ x a, optPolicy q r x = a ↔
      ((∀ b, F b x ≤ F a x) ∧ ∀ b, (∀ c, F c x ≤ F b x) → a ≤ b) := by
    intro x a
    constructor
    · rintro rfl
      refine ⟨hopt_max x, fun b hb => ?_⟩
      apply Finset.min'_le
      simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb
    · rintro ⟨ha, hmin⟩
      have hamem : a ∈ argmaxSet fun a => postReward q r a x := by
        simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha
      apply le_antisymm (Finset.min'_le _ _ hamem)
      apply Finset.le_min'
      intro b hb
      simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hmin b hb
  have hSm : ∀ b, MeasurableSet {x | ∀ c, F c x ≤ F b x} := by
    intro b
    have : {x | ∀ c, F c x ≤ F b x} = ⋂ c, {x | F c x ≤ F b x} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun c => measurableSet_le (hFm c) (hFm b)
  have hmeas : Measurable (optPolicy q r) := by
    apply measurable_to_countable'
    intro a
    have : optPolicy q r ⁻¹' {a} =
        {x | ∀ c, F c x ≤ F a x} ∩ ⋂ b, ({x | ∀ c, F c x ≤ F b x}ᶜ ∪ {_x | a ≤ b}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, key, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun b => ?_⟩
        by_cases hb : ∀ c, F c x ≤ F b x
        · exact Or.inr (h2 b hb)
        · exact Or.inl hb
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun b hb => (h2 b).resolve_left (not_not.2 hb)⟩
    rw [this]
    exact (hSm a).inter (MeasurableSet.iInter fun b => (hSm b).compl.union (MeasurableSet.const _))
  -- integrability of policy rewards
  have hruncurry : Measurable (fun z : A × Ω => r z.1 z.2) :=
    measurable_from_prod_countable_right (fun a => (hr a).1)
  have hint : ∀ π : 𝒳 → A, Measurable π → Integrable (fun z : 𝒳 × Ω => r (π z.1) z.2) p := by
    intro π hπ
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun a _ => (hr a).2.norm) ?_ ?_
    · exact (hruncurry.comp ((hπ.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      exact Finset.single_le_sum (f := fun a => ‖r a z.2‖) (fun a _ => norm_nonneg _)
        (Finset.mem_univ (π z.1))
  have hV : ∀ π : 𝒳 → A, Measurable π → value p r π = ∫ x, F (π x) x ∂p.fst := by
    intro π hπ
    have h := hint π hπ
    rw [← hpq] at h
    unfold value
    conv_lhs => rw [← hpq]
    rw [Measure.integral_compProd h]
    rfl
  have hFint : ∀ π : 𝒳 → A, Measurable π → Integrable (fun x => F (π x) x) p.fst := by
    intro π hπ
    have h := hint π hπ
    rw [← hpq] at h
    rw [Measure.compProd] at h
    have := h.integral_compProd
    exact this
  have hle : ∀ π : 𝒳 → A, Measurable π → value p r π ≤ value p r (optPolicy q r) := by
    intro π hπ
    rw [hV π hπ, hV _ hmeas]
    exact integral_mono (hFint π hπ) (hFint _ hmeas) fun x => hopt_max x (π x)
  have hne : Nonempty (Policy 𝒳 A) := ⟨⟨fun _ => Classical.arbitrary A, measurable_const⟩⟩
  have hbdd : BddAbove (Set.range fun π : Policy 𝒳 A => value p r π.1) := by
    refine ⟨value p r (optPolicy q r), ?_⟩
    rintro _ ⟨π, rfl⟩
    exact hle π.1 π.2
  have hVX : value p r (optPolicy q r) = valueOfInfo p r := by
    unfold valueOfInfo
    exact le_antisymm (le_ciSup hbdd ⟨optPolicy q r, hmeas⟩) (ciSup_le fun π => hle π.1 π.2)
  refine ⟨hmeas, hle, hVX, ?_⟩
  intro π hπ hae
  rw [← hVX, hV π hπ, hV _ hmeas]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  exact le_antisymm (hopt_max x (π x)) (hx _)
