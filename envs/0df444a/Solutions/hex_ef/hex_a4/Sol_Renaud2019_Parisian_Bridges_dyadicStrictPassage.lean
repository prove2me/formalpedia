-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.dyadicStrictPassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:27.87117+00:00
-- url     : https://prove2.me/submissions/8057ac28-ae92-400c-86f9-320cc783d835

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

open scoped Classical in
theorem solution :
    ∃ τ : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable τ ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ a : ℝ, τ (a,f) = ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞) := by
  classical
  let d (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
  let T (z : ℝ × (ℝ≥0 → ℝ)) : ℝ≥0∞ := ⨅ (n : ℕ) (k : ℕ),
      if z.1 < z.2 (d n k) then (d n k : ℝ≥0∞) else ⊤
  refine ⟨T, ?_, ?_⟩
  · exact Measurable.iInf (fun n => Measurable.iInf (fun k =>
      Measurable.ite (measurableSet_lt measurable_fst ((measurable_pi_apply _).comp measurable_snd))
        measurable_const measurable_const))
  · intro f hf a
    apply le_antisymm
    · apply le_iInf
      intro t
      apply le_iInf
      intro ht
      let k (n : ℕ) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)
      have hd : Tendsto (fun n => d n (k n)) atTop (𝓝[Ici t] t) := by
        exact tendsto_nhdsWithin_iff.2 ⟨dyadic_ceiling_nnreal_tendsto t,
          Eventually.of_forall (dyadic_ceiling_time_ge_nnreal t)⟩
      have hfd := (hf t).tendsto.comp hd
      apply ge_of_tendsto (ENNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.1 hd).1)
      filter_upwards [hfd.eventually (Ioi_mem_nhds ht)] with n hn
      have hN : a < f (d n (k n)) := hn
      exact iInf_le_of_le n (iInf_le_of_le (k n) (by simp [hN]))
    · unfold T
      apply le_iInf
      intro n
      apply le_iInf
      intro k
      by_cases h : a < f (d n k)
      · rw [if_pos h]
        exact iInf_le_of_le (d n k) (iInf_le_of_le h le_rfl)
      · simp [h]
