-- Prove2me | solution 1 for Mata2024.Bridges.rawObservedLeftLimitBefore
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:46:39.922612+00:00
-- url     : https://prove2.me/submissions/03c35de9-7c0a-4bc2-b636-1b1ff9e94abf

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g) :
    ∃ ℓ : ℝ×U → ℝ, Measurable ℓ ∧
      ∀ (u : U) (B : StieltjesFunction ℝ),
        (∀ t < 0, B t = 0) → ∀ t : ℝ,
        (∀ s : ℝ≥0, (s:ℝ) < t → B s = g (s,u)) → ℓ (t,u) = Function.leftLim B t := by
  let G (z : ℝ×U) := if 0 ≤ z.1 then g (z.1.toNNReal,z.2) else 0
  have hm : Measurable G :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (hg.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)) measurable_const
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let p (n : ℕ) (z : ℝ×U) := G (z.1-d n,z.2)
  have hp (n : ℕ) : Measurable (p n) :=
    hm.comp ((measurable_fst.sub_const _).prodMk measurable_snd)
  let ℓ (z : ℝ×U) := limUnder atTop (fun n => p n z)
  have hℓ : Measurable ℓ := (StronglyMeasurable.limUnder
    (l := atTop) (fun n => (hp n).stronglyMeasurable)).measurable
  refine ⟨ℓ,hℓ,?_⟩
  intro u B h0 t hB
  have hG (s : ℝ) (hst : s < t) : G (s,u) = B s := by
    by_cases hs : 0 ≤ s
    · simp only [G,if_pos hs]
      have h := hB s.toNNReal (by simpa only [Real.coe_toNNReal _ hs] using hst)
      rwa [Real.coe_toNNReal _ hs,eq_comm] at h
    · rw [show G (s,u) = 0 by simp [G,hs],h0 s (lt_of_not_ge hs)]
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => t-d n) atTop (𝓝[Iio t] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa only [sub_zero] using tendsto_const_nhds.sub hd
    · change t - d n < t
      exact sub_lt_self _ (by dsimp [d]; positivity)
  have H := ((B.mono.tendsto_leftLim t).comp ht).congr' (Eventually.of_forall (fun n => by
    change B (t-d n) = p n (t,u)
    exact (hG (t-d n) (sub_lt_self _ (by dsimp [d]; positivity))).symm))
  exact H.limUnder_eq
