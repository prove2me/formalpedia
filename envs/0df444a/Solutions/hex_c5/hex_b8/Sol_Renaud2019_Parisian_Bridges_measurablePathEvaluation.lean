-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.measurablePathEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:27.962161+00:00
-- url     : https://prove2.me/submissions/9b7f626e-1c4a-48f2-8e8d-f0db7e5dfa6e

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution :
    ∃ e : ℝ≥0 × (ℝ≥0 → ℝ) → ℝ, Measurable e ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t, e (t,f) = f t := by
  let c (n : ℕ) (t : ℝ≥0) : ℕ := Nat.ceil ((t:ℝ)*(2:ℝ)^n)
  let d (n k : ℕ) : ℝ≥0 := (k:ℝ≥0) / (2:ℝ≥0)^n
  let g (n : ℕ) (z : ℝ≥0 × (ℝ≥0 → ℝ)) : ℝ := z.2 (d n (c n z.1))
  have hg (n : ℕ) : Measurable (g n) := by
    intro A hA
    have H : (g n) ⁻¹' A = ⋃ k : ℕ, {z : ℝ≥0 × (ℝ≥0 → ℝ) | c n z.1 = k} ∩
        {z : ℝ≥0 × (ℝ≥0 → ℝ) | z.2 (d n k) ∈ A} := by
      ext z
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
      constructor
      · intro hz
        exact ⟨c n z.1,rfl,hz⟩
      · rintro ⟨k,hk,hz⟩
        simpa [g,hk] using hz
    rw [H]
    apply MeasurableSet.iUnion
    intro k
    have hc : Measurable (c n) := Nat.measurable_ceil.comp (measurable_subtype_coe.mul_const _)
    exact (measurableSet_eq_fun (hc.comp measurable_fst) measurable_const).inter
      (((measurable_pi_apply (d n k)).comp measurable_snd) hA)
  let E (z : ℝ≥0 × (ℝ≥0 → ℝ)) :=
    (Filter.liminf (fun n => (g n z : EReal)) atTop).toReal
  refine ⟨E, measurable_ereal_toReal.comp (Measurable.liminf (fun n =>
    continuous_coe_real_ereal.measurable.comp (hg n))), ?_⟩
  intro f hf t
  have ht : Tendsto (fun n => d n (c n t)) atTop (𝓝[Ici t] t) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨dyadic_ceiling_nnreal_tendsto t, Eventually.of_forall (dyadic_ceiling_time_ge_nnreal t)⟩
  have hK : Tendsto (fun n => (g n (t,f) : EReal)) atTop (𝓝 (f t : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp ((hf t).tendsto.comp ht)
  simpa only [E, EReal.toReal_coe] using congrArg EReal.toReal hK.liminf_eq
